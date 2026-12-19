# Critical connectivity of Kuramoto networks

[![Verify the Kuramoto threshold](https://github.com/tch-netizen/kuramoto-critical-connectivity/actions/workflows/verify.yml/badge.svg)](https://github.com/tch-netizen/kuramoto-critical-connectivity/actions/workflows/verify.yml)

Ting-Chun Huang's [*A formally verified proof of the critical connectivity of Kuramoto networks*](https://arxiv.org/abs/2612.29420) (arXiv:2612.29420) covers both the static and dynamical results. Part I determines the threshold for every local minimum of the Kuramoto energy to be synchronous. Part II proves that the threshold for almost-everywhere synchronization has the same value.

On any finite simple graph on $n\ge 2$ vertices, minimum degree at least $\mu_0(n-1)$ forces every local minimum of the homogeneous Kuramoto energy to have equal phases modulo $2\pi$. Here $\mu_0=0.69290770636958636\ldots$ is the algebraic number defined in [ExplicitCandidate.lean](lean/ExplicitCandidate.lean). Every lower threshold admits a nonsynchronous local minimum.

The static theorem is [`criticalConnectivity_eq`](lean/Round12Exact.lean). Its [clean verification transcript](evidence/20261213T022449776740Z-fresh/builds/probe0/combined.txt) reports

```text
'criticalConnectivity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Dynamical version

The [dynamical proof](dynamics/README.md) establishes that the threshold equals $\mu_0$ and that almost every initial condition synchronizes at $\mu_0$ itself, conditional on [two general analytic theorems](dynamics/lean/CitedTheorems.lean).

Start with the [standalone statement](dynamics/lean/DynamicalChallenge.lean). Run `python3 scripts/verify_dynamics.py --hashes-only` to check both releases or `python3 scripts/verify_dynamics.py --jobs 2` for the full build.

## Verify from source

The commands below build the static proof. To build both proofs, follow the [dynamical build instructions](dynamics/README.md#verify-from-source).

Use a fresh checkout with Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later. Lean 4.19.0 and [Mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) are pinned. From the repository root, run the following command. On Windows use `python` in place of `python3`.

```sh
python3 scripts/verify.py --jobs 2
```

The driver checks the manifests, fetches the pinned Mathlib cache if needed, compiles all 1,439 proof modules in a new directory and checks the type and [axiom lists](evidence/headlines.txt). For a quick integrity and statement check, use `python3 scripts/verify.py --hashes-only`. Budget several hours, 16 GB RAM and at least 12 GB free space for the complete verification.

### Lake alternative

To compile just the original theorem and its imports with Lake, use

```sh
lake exe cache get
lake build Round12Exact
```

The default library is `Round12Exact`. Its sources live in [lean/](lean/). The proof files use flat module names, so [lakefile.toml](lakefile.toml) lists all 1,439 roots. The final module prints its axioms. Use the Python driver for automatic manifest, statement and exact axiom checks.

### What is checked

Read [Challenge.lean](Challenge.lean) for the Mathlib-only definitions and statements. [Solution.lean](Solution.lean) proves them using the verified library. The two files are compiled separately. **Comparator does not support this Lean 4.19.0 project.** [scripts/verify.py](scripts/verify.py) checks the Challenge and Solution statements textually through [scripts/integrity.py](scripts/integrity.py). It compares the six theorem headers and checks that the definitions are copied from the verified library. The proofs are checked by Lean. The textual comparison does not provide Comparator's independent statement verification.

**Scope of the original release.** The [historical verification guide](docs/README.md), [statement audit](docs/STATEMENT_AUDIT.md) and [proof map](docs/PROOF_MAP.md) cover only the static theorem. The guide describes the dynamical threshold as open because it predates the dynamical proof. See the [dynamical verification guide](dynamics/README.md) for the subsequent result, its two analytic hypotheses and the commands to check it.

On main, the static driver reconstructs the pre-extension tree in a temporary directory, taking the original README, workflow and verifier from [the baseline](dynamics/baseline/). The original verifier checks that tree against the unchanged [base manifest](MANIFEST.sha256) and [supplement](MANIFEST.phase-b.sha256). Both entry points also check the current Git inventory and every new or updated file against [the dynamics manifest](MANIFEST.dynamics.sha256), excluding the manifest itself. The pinned static checkouts at 0f7b7a1 and b6dd37e retain their own verifiers. The [original release](https://github.com/tch-netizen/kuramoto-critical-connectivity/tree/0f7b7a11c82d91cceb10f426a03019ffa6849dad) uses the Python driver and predates the Lake target.

## Attribution

The critical connectivity question has a long history, including work by [Kassabov, Strogatz and Townsend](https://arxiv.org/abs/2105.11406) and [Lepsveridze and Zhang](https://arxiv.org/abs/2608.20010).

Kevin P. O'Keeffe introduced the seven-cluster construction and proposed the algebraic value $\mu_0$ in [arXiv:2610.21271](https://arxiv.org/abs/2610.21271). He proved the upper bound $0.717$ for the static threshold in [arXiv:2611.40684](https://arxiv.org/abs/2611.40684) and placed the dynamical threshold in $[\mu_0,0.717]$ in [arXiv:2612.02130](https://arxiv.org/abs/2612.02130).

O'Keeffe independently proved both thresholds equal $\mu_0$ by a different method in [*The critical connectivity of Kuramoto networks is 0.6929077...*](https://arxiv.org/abs/2612.25900) (Starling Research Institute, 2026, arXiv:2612.25900).

OpenAI Codex autonomously generated the proof and Lean code under the direction of Ting-Chun Huang. See [CITATION.cff](CITATION.cff) and the [Apache 2.0 license](LICENSE).
