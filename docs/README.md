# The exact critical connectivity of the Kuramoto energy

[![Verify the Kuramoto threshold](https://github.com/tch-netizen/kuramoto-critical-connectivity/actions/workflows/verify.yml/badge.svg)](https://github.com/tch-netizen/kuramoto-critical-connectivity/actions/workflows/verify.yml)

For every finite simple undirected graph on $n\ge 2$ vertices, if each vertex has at least $\mu_0(n-1)$ neighbours, every local minimum of the homogeneous Kuramoto energy has all phases equal modulo $2\pi$. For any smaller threshold a finite graph admits a nonsynchronous local minimum. The endpoint is included.

$$
\boxed{\mu_c=\mu_0=0.69290770636958636\ldots}
$$

The entire final step is in [Round12Exact.lean](../lean/Round12Exact.lean).

```lean
theorem criticalConnectivity_eq :
    KuramotoCore.criticalConnectivity = KuramotoCore.S7Explicit.mu0 :=
  KuramotoCore.Round12.SmallArc.critical_eq_of_twelve
    KuramotoCore.Round12.SmallArc.all_excluded
    KuramotoCore.Round12.Rays.covers_atlas
```

## The constant

Let $q_*$ be the unique root in $(0,1)$ of

$$
9q^8+72q^7+288q^6+448q^5+470q^4+88q^3-208q^2-128q-15=0.
$$

Then $\mu_0=(4+2q_*)/(7+q_*)$. Equivalently, $\mu_0$ is the unique zero of

$$
\begin{aligned}
Q(x)={}&312976x^8-1211776x^7+2547752x^6-3537088x^5\\
&+3260545x^4-1949592x^3+724012x^2-151504x+13636
\end{aligned}
$$

in $(6929077063/10^{10},6929077064/10^{10})$. Lean verifies [both](../lean/S7Algebra.lean) [characterizations](../lean/CandidatePolynomial.lean). The [definition](../lean/ExplicitCandidate.lean) of the real number uses only a scalar polynomial cut.

## Scope and credits

The [statement audit](STATEMENT_AUDIT.md) relates every definition to the informal problem. A local minimum here includes a degenerate minimum. The [proof map](PROOF_MAP.md) explains the two bounds and the finite certificates.

We use the local-minimum formulation of the critical connectivity question studied by [Kassabov, Strogatz and Townsend](https://arxiv.org/abs/2105.11406), [Lepsveridze and Zhang](https://arxiv.org/abs/2608.20010) and [O'Keeffe](https://arxiv.org/abs/2611.40684). For convergence to synchrony from almost every initial condition, [O'Keeffe's dynamical result](https://arxiv.org/abs/2612.02130) and the lower construction give $\mu_0\le\mu_{\rm dyn}\le 0.717$. Its exact value remains open. A characterization of the local minima alone does not control the basins of degenerate critical points.

The seven-cluster lower-bound construction and the proposed algebraic value are due to [Kevin P. O'Keeffe](https://arxiv.org/abs/2610.21271). His [upper-bound paper](https://arxiv.org/abs/2611.40684) provides context for the trial rotations and the treatment of the square configuration.

## Ten-minute statement review

Read [Challenge.lean](../Challenge.lean) first. It is the only project file needed to inspect **what the theorem says**. Its three imports come from Mathlib. It spells out the graph, energy, degree ratio, synchrony, local minimality, threshold and both scalar polynomials. The last statement identifies the unique root in the isolating interval and explicitly quantifies over all higher and lower thresholds. The separate endpoint theorem includes equality.

The six missing proofs there are deliberate. [Solution.lean](../Solution.lean) imports the verified library alone. Its first five proofs directly reference existing theorems. The last combines them into one specification. The verifier compiles the two modules in separate processes, compares their theorem headers, and checks the copied definitions against the frozen files. The axiom probe imports only the solution. See [the line-by-line audit](STATEMENT_AUDIT.md).

## One-command verification

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later. Use a fresh Git clone and run from the repository root. With elan on the path, the pinned installation is selected by `lean-toolchain`. The driver fetches the Mathlib cache when it is absent.

| Platform | Command |
|---|---|
| macOS or Linux | `python3 scripts/verify.py --jobs 2` |
| Windows PowerShell | `python scripts/verify.py --jobs 2` |

The same procedure with dependency preparation shown explicitly is

```sh
elan toolchain install leanprover/lean4:v4.19.0
python3 scripts/verify.py --hashes-only
lake exe cache get
python3 scripts/verify.py --jobs 2
```

On Windows, `python` can replace `python3`. Allow roughly 7–10 hours for two workers, 16 GB RAM and at least 12 GB free storage. The original three-worker build took about 5 hours 15 minutes. The actual time depends on the machine. Use `--jobs 1` if memory is tight. Use a fresh checkout for each verification. Mathlib cache availability for older versions is discussed by the [Mathlib Initiative](https://leanprover-community.github.io/blog/posts/modernizing-the-mathlib-cache-infrastructure/).

For a Lake-only build, run `lake exe cache get` followed by `lake build Round12Exact`. This compiles the proof library at the default target and prints the original theorem’s axioms. The Python driver additionally verifies manifests, compares statement text and performs the strict axiom audit. It compiles `Round12Exact` and its dependencies in topological order. Project objects are built in a new directory and hashed. No original project object is a build input. Every module must compile without warnings except for the six expected statement placeholders. The final probe checks the precise type and rejects any change to the list of axioms for each theorem. The [recorded output](../evidence/headlines.txt) includes

```text
'criticalConnectivity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KuramotoVerification.threshold_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How far the check goes

The proof relies on the Lean 4.19.0 kernel, the toolchain and the imported packages, pinned by [lake-manifest.json](../lake-manifest.json) at [Mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Exact proofs check the certificates discovered by numerical searches.

This layout follows [Anthropic's formal-math projects](https://github.com/anthropics/formal-math) and the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate). The template requires Lean 4.35.0-rc2 or later for the integrated comparator. The standalone [Comparator](https://github.com/leanprover/comparator) has no supported matching verification setup for this 4.19.0 project. We kept the verified version. The [configuration](../comparator.json) lists the intended comparisons. No Comparator, independent-kernel or registry acceptance is claimed.

The [CI workflow](../.github/workflows/verify.yml) runs on pushes and manual dispatch. Eight consecutive jobs pass only hashed project objects and a separate cache of Mathlib dependency archives. Each has a 350-minute limit. The final job also runs [lean4checker v4.19.0](https://github.com/leanprover/lean4checker/tree/e11f65c651edd58d68ba260015d2bfde5102cd7f) on the declarations of `Round12Exact` and `Solution` relative to their imports. It uses Lean's own kernel. To include the same replay locally, build that revision in a separate checkout with `lake build lean4checker` and pass `--checker` followed by the executable path to the verification command.

## Directory map

* [lean/](../lean/) contains the original 1,439 modules. [PROOF_MAP.md](PROOF_MAP.md) gives the main reasoning steps.
* [scripts/](../scripts/) contains the verification driver, source checks, direct imports and stage boundaries.
* [MANIFEST.sha256](../MANIFEST.sha256) covers the proof library, dependency and build configuration, original evidence, root README and standalone driver. [MANIFEST.phase-b.sha256](../MANIFEST.phase-b.sha256) covers that first manifest and every addition except itself. Together they cover the full tracked tree except the supplemental manifest.
* [evidence/](../evidence/) includes the original build data and the new [local check record](../evidence/WRAPPER_CHECKS.md).
* [formalization.yaml](../formalization.yaml) describes authorship, scope and provenance.

## How this proof was produced

Ting-Chun Huang designed and directed the research. OpenAI Codex autonomously generated the mathematical arguments and Lean code in this project. An independent AI review checked the statement and non-circularity. That review covered a narrower question than external mathematical peer review.

## How to cite

Ting-Chun Huang, *The exact critical connectivity for local minima of the Kuramoto energy* (2026), [Lean formalization](https://github.com/tch-netizen/kuramoto-critical-connectivity). Include the precise commit used for verification. See [CITATION.cff](../CITATION.cff) and [Apache 2.0](../LICENSE).
