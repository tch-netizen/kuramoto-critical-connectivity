"""Build and probe the dynamical modules using the checked static objects."""
import argparse
import concurrent.futures as cf
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / 'scripts'
SRC = ROOT / 'dynamics/lean'
OUT = ROOT / '.lake/dynamics'
OBJECTS = OUT / 'objects'

if __name__ == '__main__' and '--worker' not in sys.argv[1:]:
    sys.exit(sp.call([sys.executable, str(SCRIPTS / 'verify_dynamics.py'), *sys.argv[1:]],
                     cwd=ROOT))

sys.path.insert(0, str(SCRIPTS))
from verify import OBJECTS as STATIC, AXIOMS, check, digest, env_for, memory_ok, read

EXPECTED = '[' + ', '.join(AXIOMS) + ']'
TYPES = {
    'Dynamics.Quarter.exact_dynamic_threshold':
        'Dynamics.Cited.Lojasiewicz → Dynamics.Cited.LimitingSecants → '
        'Dynamics.Quarter.dynamicalThreshold = KuramotoCore.S7Explicit.mu0 ∧ '
        'Dynamics.Quarter.UniversalDynamics KuramotoCore.S7Explicit.mu0',
    'Dynamics.Challenge.solution': 'Dynamics.Challenge.Statement',
    'Dynamics.Quarter.lowerFamily_mu0': 'Dynamics.Quarter.LowerFamily KuramotoCore.S7Explicit.mu0',
    'Dynamics.Quarter.flatTransfer_mu0': 'Dynamics.Quarter.FlatTransfer KuramotoCore.S7Explicit.mu0',
    'Dynamics.Quarter.universalDynamics_iff_mu0_le':
        'Dynamics.Cited.Lojasiewicz → Dynamics.Cited.LimitingSecants → '
        '∀ τ : ℝ, Dynamics.Quarter.UniversalDynamics τ ↔ KuramotoCore.S7Explicit.mu0 ≤ τ',
}


def audit(folder, names):
    index = folder / 'objects.json'
    expected = {name + '.olean' for name in names} | {index.name}
    files = list(folder.iterdir())
    check({p.name for p in files} == expected and all(
        p.is_file() and not p.is_symlink() and p.resolve() == p for p in files),
        'Unexpected object inventory in ' + str(folder))
    hashes = read(index)
    check(isinstance(hashes, dict) and hashes.keys() == set(names), 'Wrong module set in ' + str(index))
    for name, value in hashes.items():
        check(digest(folder / (name + '.olean')) == value, 'Object changed: ' + name)
    return hashes


def dependencies(static):
    sources = {p.stem: p for p in sorted(SRC.glob('*.lean'))}
    check(len(sources) == 60 and not sources.keys() & static, 'Unexpected dynamical modules')
    deps = {}
    for name, path in sources.items():
        imports = set(re.findall(r'^import ([\w.]+)', path.read_text(encoding='utf8'), re.M))
        unknown = {m for m in imports - sources.keys() - static
                   if m.split('.')[0] not in ('Lean', 'Mathlib')}
        check(not unknown, f'Unknown imports in {name}: {unknown}')
        deps[name] = imports & sources.keys()
    return deps


def invoke(cmd, env, cwd, log):
    proc = sp.run(cmd, cwd=cwd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=5400)
    (OUT / log).write_bytes(proc.stdout)
    text = proc.stdout.decode('utf8', errors='replace')
    check(proc.returncode == 0 and not re.search(r'\b(error|warning):', text, re.I),
          log + ' failed:\n' + text[-3000:])
    normalized = ' '.join(text.split())
    for report in re.findall(r'depends on axioms: (\[[^\]]*\])', normalized):
        check(report == EXPECTED, log + ' unexpected axioms: ' + report)
    return text


def compile_one(name, exe, env):
    start = time.monotonic()
    obj = OBJECTS / (name + '.olean')
    invoke([exe, '--root=' + str(SRC), '-o', str(obj), str(SRC / (name + '.lean'))],
           env, SRC, name + '.log')
    return name, digest(obj), round(time.monotonic() - start, 2)


def build(deps, jobs, exe, env):
    check(not OUT.exists(), 'Move .lake/dynamics out of the checkout before a fresh build.')
    OBJECTS.mkdir(parents=True)
    pending, active, done = list(deps), set(), {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            check(not (OUT / 'STOP').exists(), 'Stop requested')
            ready = [m for m in pending if deps[m] <= done.keys()]
            for name in ready[:jobs - len(active)]:
                if active and not memory_ok():
                    break
                pending.remove(name)
                active.add(pool.submit(compile_one, name, exe, env))
                if len(active) < jobs:
                    time.sleep(.5)
            check(active, 'Dependency deadlock')
            finished, active = cf.wait(active, timeout=10, return_when=cf.FIRST_COMPLETED)
            for future in finished:
                name, value, seconds = future.result()
                done[name] = value
                print(f'{len(done)}/{len(deps)} PASS {name} {seconds}s', flush=True)
    (OBJECTS / 'objects.json').write_text(json.dumps(done, indent=2, sort_keys=True), encoding='utf8')


def probe(exe, env):
    src = OUT / 'Check.lean'
    src.write_text('import DynamicalSolution\n' +
                   ''.join(f'example : {typ} := @{name}\n' for name, typ in TYPES.items()) +
                   ''.join(f'#print axioms {name}\n' for name in TYPES), encoding='utf8')
    text = invoke([exe, str(src)], env, OUT, 'probe.txt')
    print(text, end='', flush=True)
    expected = ' '.join(f"'{name}' depends on axioms: {EXPECTED}" for name in TYPES)
    check(' '.join(text.split()) == expected, 'Unexpected dynamical axiom reports')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--worker', action='store_true', required=True)
    parser.add_argument('--jobs', type=int, choices=range(1, 5), default=2)
    parser.add_argument('--stage', choices=['all', 'build', 'probe'], default='all')
    args = parser.parse_args()
    static = set(read(SCRIPTS / 'deps.json'))
    check(len(static) == 1439, 'Expected 1439 static modules')
    before = audit(STATIC, static)
    deps = dependencies(static)
    exe, env = env_for(ROOT / '.lake/packages')
    env['LEAN_PATH'] = str(OBJECTS) + os.pathsep + env['LEAN_PATH']
    if args.stage != 'probe':
        build(deps, args.jobs, exe, env)
    hashes = audit(OBJECTS, deps)
    if args.stage != 'build':
        probe(exe, env)
        check(audit(OBJECTS, deps) == hashes, 'Dynamical objects changed during probe')
    check(audit(STATIC, static) == before, 'Static objects changed during verification')
    print('PASS: dynamical stage ' + args.stage, flush=True)


if __name__ == '__main__':
    main()
