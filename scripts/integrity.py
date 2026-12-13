"""Source and statement checks for the fixed release. No external Python packages."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BASE = 'MANIFEST.sha256'
EXTRA = 'MANIFEST.phase-b.sha256'
CORE = '21343b71c362c0e23d6c89249078e1833120ad6ac6cb6796916f7ba670b910ea'
BASE_HASH = 'ffada325369957dad33c3b85e0fd42d0173c29be671346f4caa3d11236e5b418'
FORBIDDEN = re.compile(r'\b(sorry|admit|native_decide|implemented_by|extern|unsafe|axiom)\b')
# Two English verbs in the original docstrings are not tactic invocations.
COMMENTS = {
    ('lean/NearQuarterRepair.lean', 22): '/-- Actual retained vertex sets admit an exactly balanced fractional repair.',
    ('lean/QuarterRepairTargets.lean', 61): '/-- Four groups with nearly matching adjacent degrees admit common target',
}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def listing(manifest):
    result = {}
    for line in (ROOT / manifest).read_text(encoding='utf8').splitlines():
        match = re.fullmatch(r'([0-9a-f]{64})  (.+)', line)
        require(match is not None, 'Malformed entry in ' + manifest)
        digest, name = match.groups()
        path = ROOT / name
        require(not path.is_symlink() and path.resolve().is_relative_to(ROOT), name)
        require(name not in result and path.is_file(), name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, 'SHA-256 mismatch: ' + name)
        result[name] = digest
    return result

def statements():
    c, s = [(ROOT / (name+'.lean')).read_text(encoding='utf8') for name in ('Challenge','Solution')]
    require(re.findall(r'^import (.+)$', c, re.M) == [
        'Mathlib.Combinatorics.SimpleGraph.Finite',
        'Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic',
        'Mathlib.Topology.Order.LocalExtr'], 'Challenge imports')
    require(re.findall(r'^import (.+)$', s, re.M) == ['Round12Exact'], 'Solution imports')
    for mod, a, b in [('KuramotoCore',19,52), ('CriticalThreshold',36,37), ('S7Algebra',7,9),
                      ('S7Algebra',12,12), ('ExplicitCandidate',6,10), ('CandidatePolynomial',6,8)]:
        lines = (ROOT/'lean'/(mod+'.lean')).read_text(encoding='utf8').splitlines()
        require('\n'.join(lines[a-1:b]) in c, 'Changed definitions: ' + mod)
    cfg = json.loads((ROOT/'comparator.json').read_text(encoding='utf8'))
    headers = lambda t: re.findall(r'^theorem (.*?)(?= :=\n)',t,re.M|re.S)
    hc = headers(c)
    require(len(hc) == 6 and hc == headers(s), 'Headline statement mismatch')
    names = ['KuramotoVerification.' + h.split()[0] for h in hc]
    require(cfg == dict(challenge_module='Challenge', solution_module='Solution',
        theorem_names=names, permitted_axioms=['propext','Classical.choice','Quot.sound']), 'Comparator config')
    return names

def audit():
    original = listing(BASE)
    added = listing(EXTRA)
    require(not (original.keys() & added.keys()), 'Duplicate manifest entries')
    require(len(original) == 1451 and added[BASE] == BASE_HASH, 'Phase A inventory')
    require(original['lean/KuramotoCore.lean'] == CORE, 'Core hash')
    files = set(original) | set(added) | {EXTRA}
    if (ROOT/'.git').exists():
        git = subprocess.check_output(['git','-C',str(ROOT),'ls-files','-z'])
        require(files == set(git.decode().rstrip('\0').split('\0')), 'Tracked file set')
    lean = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*.lean')
            if not (set(p.relative_to(ROOT).parts) & {'.git','.lake'})}
    require(lean == {name for name in files if name.endswith('.lean')} and len(lean) == 1441,
            'Unexpected Lean sources')
    holes = 0
    for name in sorted(lean):
        src = (ROOT/name).read_text(encoding='utf8')
        for hit in FORBIDDEN.finditer(src):
            n = 1 + src.count('\n', 0, hit.start())
            line = src.splitlines()[n-1]
            if name == 'Challenge.lean' and line.strip() == 'by sorry':
                holes += 1
            else:
                require(COMMENTS.get((name,n)) == line, f'Forbidden token at {name}:{n}')
    require(holes == 6, 'Unexpected placeholder count')
    names = statements()
    print(f'PASS: {len(original)} original entries, {len(added)} supplemental entries, '
          'six matching statements and no forbidden proof tokens.', flush=True)
    return names

if __name__ == '__main__':
    audit()
