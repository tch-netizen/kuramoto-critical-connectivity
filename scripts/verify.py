"""Rebuild the verified source closure with Lean 4.19.0, then check the exact theorem."""
import argparse, concurrent.futures as cf, ctypes, hashlib, json, os, re
from pathlib import Path
import subprocess as sp
import sys, time


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'lean'
HERE = ROOT / 'scripts'
OUT = ROOT / '.lake' / 'verification'
OBJECTS = OUT / 'objects'
TARGET = 'Round12Exact'
CLAIM = 'criticalConnectivity_eq'
TYPE = 'KuramotoCore.criticalConnectivity = KuramotoCore.S7Explicit.mu0'
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
def check(ok, what):
    if not ok:
        raise RuntimeError(what)

def read(path):
    return json.loads(path.read_text(encoding='utf-8'))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def inputs():
    if (ROOT / 'Challenge.lean').exists() or (ROOT / 'MANIFEST.phase-b.sha256').exists():
        from integrity import audit
        audit()
    files = (ROOT / 'MANIFEST.sha256').read_text(encoding='utf-8').splitlines()
    listing = {s[66:]: s[:64] for s in files}
    check(len(files) == len(listing) == 1451, 'Manifest length')
    check(listing['lean/KuramotoCore.lean'] ==
          '21343b71c362c0e23d6c89249078e1833120ad6ac6cb6796916f7ba670b910ea', 'Frozen core')
    for path, expected in listing.items():
        check(digest(ROOT / path) == expected, 'SHA-256: '+path)
    order = read(ROOT / 'evidence' / 'summary.json')['completed_modules']
    modules = set(order)
    check(len(order) == len(modules) == 1439 and order[-1] == TARGET, 'Module inventory')
    check({p.name for p in SRC.glob('*.lean')} == {m+'.lean' for m in order}, 'Source inventory')
    deps = {}
    for m in order:
        text = (SRC / (m+'.lean')).read_text(encoding='utf8')
        deps[m] = [x for x in re.findall(r'^import\s+([A-Za-z0-9_.]+)',text,re.M) if x in modules]
    if (HERE / 'deps.json').is_file():
        schedule = read(HERE / 'deps.json')
        check(schedule == deps, 'Import graph')
        deps = schedule
    seen = set()
    for name, refs in deps.items():
        check(name.isidentifier() and set(refs) <= seen, 'Dependency order: '+name)
        path = 'lean/'+name+'.lean'
        check(digest(ROOT / path) == listing[path], 'Source SHA-256: '+path)
        seen.add(name)
    needed = {TARGET}
    for name in reversed(deps):
        if name in needed:
            needed.update(deps[name])
    check(needed == seen and len(seen) == 1439, 'Incomplete target closure')
    print('PASS: 1439 source hashes, target '+TARGET, flush=True)
    return deps

def env_for(packages):
    pkg_paths = []
    for dep in read(ROOT / 'lake-manifest.json')['packages']:
        folder = packages / dep['name']
        actual = sp.check_output(['git', '-C', str(folder), 'rev-parse', 'HEAD'], text=True).strip()
        check(actual == dep['rev'], 'Pinned commit: '+dep['name'])
        path = folder / '.lake/build/lib/lean'
        if path.is_dir():
            pkg_paths.append(str(path))
    check(any((Path(p) / 'Mathlib.olean').is_file() for p in pkg_paths),
          'Fetch the Mathlib cache before verifying')
    prefix = Path(sp.check_output(['lean', '--print-prefix'], cwd=ROOT, text=True).strip())
    exe = prefix / 'bin' / ('lean.exe' if os.name=='nt' else 'lean')
    v = sp.check_output([str(exe),'--version'], text=True).strip()
    check('version 4.19.0,' in v, v)
    print(v, flush=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(OBJECTS), *sorted(pkg_paths)]),
               LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS='1')
    return str(exe), env

def memory_ok():
    if sys.platform == 'win32':
        class Mem(ctypes.Structure):
            _fields_ = [('length',ctypes.c_uint32),('load',ctypes.c_uint32)] + [
                (n,ctypes.c_uint64) for n in ('total','free','commit','room','vm','avail','extra')]
        data = Mem()
        data.length = ctypes.sizeof(data)
        check(ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(data)), 'Memory status')
        return min(data.free,data.room) >= 5200*1024**2
    if Path('/proc/meminfo').is_file():
        avail = re.search(r'MemAvailable:\s+([0-9]+)', Path('/proc/meminfo').read_text())
        return not avail or int(avail[1]) >= 5200*1024
    return True

def obj(m):
    return OBJECTS / (m+'.olean')

def compile_one(name, exe, env):
    start = time.monotonic()
    cmd = [exe, '--root='+str(SRC), '-o', str(obj(name)), str(SRC / (name+'.lean'))]
    proc = sp.run(cmd, env=env, cwd=SRC, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=5400)
    text = proc.stdout.decode('utf-8', errors='replace')
    (OUT / (name+'.log')).write_bytes(proc.stdout)
    check(proc.returncode==0 and obj(name).is_file() and not re.search(r'\b(error|warning):',text,re.I),
          name+' failed:\n'+text[-3000:])
    return name, round(time.monotonic()-start,2), digest(obj(name))

def original_probe(exe,env):
    src = OUT / 'Check.lean'
    src.write_text(f'import {TARGET}\nexample : {TYPE} := {CLAIM}\n#check @{CLAIM}\n#print axioms {CLAIM}\n',
                   encoding='utf-8')
    proc = sp.run([exe,str(src)], env=env, cwd=OUT, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=5400)
    (OUT / 'probe.txt').write_bytes(proc.stdout)
    text = proc.stdout.decode('utf-8',errors='replace')
    print(text,flush=True)
    expected = f"{CLAIM} : {TYPE} '{CLAIM}' depends on axioms: ["+', '.join(AXIOMS)+']'
    check(proc.returncode==0 and ' '.join(text.split())==expected, 'Unexpected type or axioms')

def probe(exe, env, checker=None):
    if not (ROOT / 'Challenge.lean').is_file():
        return original_probe(exe,env)
    from integrity import statements
    # Build the statements and proofs in separate processes with disjoint output paths.
    proof = OUT / 'proof'
    statement = OUT / 'statement'
    for directory in (proof,statement):
        directory.mkdir()
    def invoke(cmd, environment, log):
        proc = sp.run(cmd, cwd=ROOT, env=environment, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=5400)
        (OUT / log).write_bytes(proc.stdout)
        text = proc.stdout.decode('utf8',errors='replace')
        print(text,end='',flush=True)
        check(proc.returncode == 0, log+' failed')
        return text
    packages = env['LEAN_PATH'].split(os.pathsep)[1:]
    chal = invoke([exe,'--root=.','-o',str(statement/'Challenge.olean'),'Challenge.lean'],
                  dict(env, LEAN_PATH=os.pathsep.join(packages)), 'Challenge.txt')
    check(chal.count("declaration uses 'sorry'") == 6 and chal.count('warning:') == 6, 'Challenge diagnostics')
    sol = invoke([exe,'--root=.','-o',str(proof/'Solution.olean'),'Solution.lean'], env, 'Solution.txt')
    check(not sol.strip(), 'Solution diagnostics')
    env = dict(env, LEAN_PATH=str(proof)+os.pathsep+env['LEAN_PATH'])
    src = OUT / 'Check.lean'
    names = [CLAIM, *statements()]
    src.write_text(f'import Solution\nexample : {TYPE} := {CLAIM}\n#check @{CLAIM}\n' +
                   ''.join('#print axioms '+n+'\n' for n in names), encoding='utf8')
    text = invoke([exe,str(src)],env,'probe.txt')
    expected = f"{CLAIM} : {TYPE} " + ' '.join(
        f"'{n}' depends on axioms: ["+', '.join(AXIOMS)+']' for n in names)
    check(' '.join(text.split()) == expected, 'Unexpected type or axiom list')
    if checker:
        invoke([str(checker.resolve()),'-v',TARGET,'Solution'],
               dict(env,LEAN_ABORT_ON_PANIC='1'),'replay.txt')

def verify(args):
    deps = inputs()
    if args.hashes_only:
        return
    if not (args.packages/'mathlib/.lake/build/lib/lean/Mathlib.olean').exists():
        sp.run(['lake','exe','cache','get'],cwd=ROOT,check=True)
    exe,env = env_for(args.packages.resolve())
    if args.stage:
        cuts = [0]+read(HERE / 'stages.json')
        check(len(cuts)==9 and cuts[-1]==len(deps) and sorted(set(cuts))==cuts, 'Stage boundaries')
        start,end = cuts[args.stage-1:args.stage+1]
    else:
        start,end = 0,len(deps)
    names = list(deps)
    if start==0:
        check(not OUT.exists(),'Start in a clean tree. Move .lake/verification out of the checkout first.')
        OBJECTS.mkdir(parents=True)
        done = {}
    else:
        done = read(OBJECTS / 'objects.json')
    check(set(done)==set(names[:start]),'Wrong predecessor stage')
    def audit():
        check({p.stem for p in OBJECTS.glob('*.olean')}==set(done),'Unexpected object set')
        for m,h in done.items():
            check(digest(obj(m))==h,'Object changed: '+m)
    audit()
    pending = names[start:end]
    active = set()
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or active:
            check(not (OUT / 'STOP').exists(), 'Stop requested')
            ready = [m for m in pending if all(p in done for p in deps[m])]
            for m in ready[:args.jobs-len(active)]:
                if active and not memory_ok():
                    break
                pending.remove(m)
                active.add(pool.submit(compile_one,m,exe,env))
                if len(active)<args.jobs:
                    time.sleep(.5)
            check(active,'Dependency deadlock')
            finished,active = cf.wait(active, timeout=10, return_when=cf.FIRST_COMPLETED)
            for f in finished:
                m,t,h = f.result()
                done[m] = h
                print(f'{len(done)}/{end} PASS {m} {t}s',flush=True)
    audit()
    inputs()
    if end==len(deps):
        probe(exe,env,args.checker)
        audit()
    (OBJECTS / 'objects.json').write_text(json.dumps(done,indent=2),encoding='utf-8')
    print('PASS: verified through module',end,flush=True)

if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--hashes-only',action='store_true')
    p.add_argument('--jobs',type=int,choices=range(1,5),default=2)
    p.add_argument('--stage',type=int,choices=range(1,9))
    p.add_argument('--packages',type=Path,default=ROOT/'.lake/packages')
    p.add_argument('--checker',type=Path,help='Pinned lean4checker binary for the two final modules')
    verify(p.parse_args())
