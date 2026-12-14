"""Check both release inventories and build the dynamical proof from source."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DYN = ROOT / 'dynamics'
INDEX = 'MANIFEST.dynamics.sha256'
PINNED = {
    'MANIFEST.sha256': 'ffada325369957dad33c3b85e0fd42d0173c29be671346f4caa3d11236e5b418',
    'MANIFEST.phase-b.sha256': 'bcd62f635dcc50041a9858d25ce5a678c1dc5a1923d11351ed3f59d02052f37d',
}
CHANGED = {'README.md', '.github/workflows/verify.yml', 'scripts/verify.py'}
ORIGINAL = {name: 'dynamics/baseline/' + Path(name).name + '.txt' for name in CHANGED}
BANNED = re.compile(r'\b(?:sorry|admit|native_decide|implemented_by|extern|unsafe|axiom|'
                    r'debug\.skipKernelTC|addDeclWithoutChecking)\b')


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def regular(name):
    path = ROOT / name
    check(path.is_file() and path.resolve() == path and not path.is_symlink(),
          'Expected regular file: ' + name)
    return path


def manifest(name):
    entries = {}
    for line in regular(name).read_text(encoding='utf8').splitlines():
        m = re.fullmatch(r'([0-9a-f]{64})  ([A-Za-z0-9_.\-/]+)', line)
        check(m, 'Malformed entry in ' + name)
        digest, filename = m.groups()
        check(not filename.startswith('/') and all(p not in ('', '.', '..')
              for p in filename.split('/')) and filename not in entries, 'Bad path: ' + filename)
        entries[filename] = digest
    return entries


def release_inputs():
    """Verify the exact historical bytes and every live file in the extension."""
    for name, digest in PINNED.items():
        check(hashlib.sha256(regular(name).read_bytes()).hexdigest() == digest,
              'Changed static manifest: ' + name)
    base, extra = [manifest(name) for name in PINNED]
    frozen = set(base) | set(extra) | set(PINNED)
    check(len(frozen) == 1469 and CHANGED <= frozen, 'Static file inventory')
    current = manifest(INDEX)
    check(set(current) & frozen == CHANGED and INDEX not in current, 'Changed file inventory')
    check(set(ORIGINAL.values()) <= set(current) and 'scripts/verify_dynamics.py' in current,
          'Missing verifier or baseline')
    check(all(p in CHANGED or p == 'scripts/verify_dynamics.py' or p.startswith('dynamics/')
              for p in current), 'Unrecognized extension path')
    for name, expected in current.items():
        check(hashlib.sha256(regular(name).read_bytes()).hexdigest() == expected,
              'SHA-256 mismatch: ' + name)
    nested = manifest('dynamics/' + INDEX)
    check(nested == {p[len('dynamics/'):]: h for p, h in current.items()
                     if p.startswith('dynamics/') and p != 'dynamics/' + INDEX},
          'Dynamical subdirectory manifest')
    expected = frozen | set(current) | {INDEX}
    if (ROOT / '.git').exists():
        tracked = sp.check_output(['git', '-C', str(ROOT), 'ls-files', '-z'])
        files = set(tracked.decode('utf8').rstrip('\0').split('\0'))
        check(files == expected, 'Unexpected Git inventory: ' + str(sorted(files ^ expected)[:10]))
    lean = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*.lean')
            if not set(p.relative_to(ROOT).parts) & {'.lake', '.git'}}
    check(lean == {p for p in expected if p.endswith('.lean')}, 'Unexpected Lean sources')
    sources = {p for p in current if p.endswith('.lean')}
    check(len(sources) == 60 and all(re.fullmatch(r'dynamics/lean/\w+\.lean', p) for p in sources),
          'Expected 60 dynamical sources')
    for name in sorted(sources):
        text = regular(name).read_text(encoding='utf8')
        hit = BANNED.search(text)
        if hit:
            line = text.count('\n', 0, hit.start()) + 1
            raise RuntimeError(f'Forbidden token {hit.group()} at {name}:{line}')
    print(f'PASS: {len(current)} extension hashes, 60 dynamical modules, clean source scan.',
          flush=True)

    # Reconstruct the original tree even in a shallow clone. No Git history,
    # private object store or previously compiled proof is required.
    with tempfile.TemporaryDirectory(prefix='kuramoto-static-') as tmp:
        folder = Path(tmp)
        for name in sorted(frozen):
            dest = folder / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            source = regular(ORIGINAL.get(name, name))
            check(hashlib.sha256(source.read_bytes()).hexdigest() ==
                  (base.get(name) or extra.get(name) or PINNED[name]), 'Static SHA-256: ' + name)
            shutil.copyfile(source, dest)
        sp.run([sys.executable, '-B', 'scripts/verify.py', '--hashes-only'],
               cwd=folder, check=True)
    return json.loads((ROOT / 'scripts/deps.json').read_text(encoding='utf8'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hashes-only', action='store_true')
    parser.add_argument('--jobs', type=int, choices=range(1, 5), default=2)
    parser.add_argument('--stage', choices=['all', 'build', 'probe'], default='all',
                        help='Use build and probe separately for same-run CI artifacts.')
    args = parser.parse_args()
    release_inputs()
    if args.hashes_only:
        return
    static = ROOT / '.lake/verification/objects/objects.json'
    if not static.is_file():
        check(args.stage == 'all', 'Missing static stage 8 artifact')
        sp.run([sys.executable, 'scripts/verify.py', '--jobs', str(args.jobs)],
               cwd=ROOT, check=True)
    sp.run([sys.executable, str(DYN / 'scripts/verify_dynamics.py'), '--worker',
            '--stage', args.stage, '--jobs', str(args.jobs)], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
