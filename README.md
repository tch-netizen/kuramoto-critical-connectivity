# The exact critical connectivity for local minima of the Kuramoto energy

Independent CI verification in progress

On any finite simple graph on $n\ge 2$ vertices, minimum degree at least $\mu_0(n-1)$ forces every local minimum of the homogeneous Kuramoto energy to have equal phases modulo $2\pi$. Here $\mu_0=0.69290770636958636\ldots$ is the algebraic number defined in [ExplicitCandidate.lean](lean/ExplicitCandidate.lean). Every lower threshold admits a nonsynchronous local minimum. The question of convergence from almost every initial condition remains open.

The theorem is [`criticalConnectivity_eq`](lean/Round12Exact.lean). Its [clean verification transcript](evidence/20261213T022449776740Z-fresh/builds/probe0/combined.txt) reports

```text
'criticalConnectivity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Build from source

Use a fresh checkout, Git, elan and Python 3.10 or later. The pinned versions are Lean 4.19.0 and [Mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). These commands use Lake for the dependencies and compile the proof in the [recorded order](evidence/summary.json). On Windows use `python` for `python3`. The serial build takes several hours.

```sh
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
lake env python3 -c "import os,json,subprocess as sp; d='.lake/replay'; os.mkdir(d); os.environ['LEAN_PATH']=os.path.abspath(d)+os.pathsep+os.environ['LEAN_PATH']; [sp.run(['lean','--root=lean','-o',d+'/'+m+'.olean','lean/'+m+'.lean'],check=True) for m in json.load(open('evidence/summary.json'))['completed_modules']]"
```

[MANIFEST.sha256](MANIFEST.sha256) covers every tracked file except the manifest itself. The [evidence](evidence/) includes the original statement review.

## Attribution

The critical connectivity question has a long history, including work by [Kassabov, Strogatz and Townsend](https://arxiv.org/abs/2105.11406) and [Lepsveridze and Zhang](https://arxiv.org/abs/2608.20010). Kevin P. O'Keeffe introduced the seven-cluster lower-bound construction and the proposed algebraic value. See [Beyond 11/16](https://arxiv.org/abs/2610.21271) and [Below 3/4](https://arxiv.org/abs/2611.40684). OpenAI Codex autonomously generated the proof and Lean code under the direction of Ting-Chun Huang. See [CITATION.cff](CITATION.cff) and the [Apache 2.0 license](LICENSE).
