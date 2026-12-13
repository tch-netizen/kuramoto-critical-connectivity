# What the verified statements mean

The reference formulation is O'Keeffe's [static paper, Section I, equations (1)–(3)](https://arxiv.org/pdf/2611.40684v1#page=1). The [seven-cluster paper, Theorem 1](https://arxiv.org/pdf/2610.21271v2#page=2) supplies the candidate and lower construction. The formalization proves equality by adding a matching upper bound. It does not assert that the cited papers already proved the equality.

## Read the definitions

| [Challenge.lean](../Challenge.lean) | Meaning and corresponding library source |
|---|---|
| [1–3](../Challenge.lean#L1-L3) | Only Mathlib supplies imports. The proof library is absent from the statement environment. |
| [9–10](../Challenge.lean#L9-L10) | `Graph n` is a simple undirected loopless graph on `Fin n`. `Phase n` gives one real lift of each angle. See [KuramotoCore 19–20](../lean/KuramotoCore.lean#L19-L20). |
| [12–14](../Challenge.lean#L12-L14) | `minimumDegree` uses the Mathlib minimum of the graph degrees. Self-loops are excluded. See [22–24](../lean/KuramotoCore.lean#L22-L24). |
| [16–18](../Challenge.lean#L16-L18) | The density is $\delta/(n-1)$. Subtraction occurs in the naturals and the quotient in the reals. Both quantified problems require $n\ge2$. See [27–28](../lean/KuramotoCore.lean#L27-L28). |
| [20–24](../Challenge.lean#L20-L24) | Equation (2) of the static paper sums $1-\cos(\theta_i-\theta_j)$ once per edge. The conditions $i<j$ and adjacency select precisely those terms. See [31–34](../lean/KuramotoCore.lean#L31-L34). |
| [26–28](../Challenge.lean#L26-L28) | `IsLocalMinimum` is [Mathlib's IsLocalMin](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Topology/Order/LocalExtr.lean) on the finite product of real lines. A neighbourhood with no lower value suffices, including degenerate minima. Periodicity permits local lifts. See [37–38](../lean/KuramotoCore.lean#L37-L38) and [the static paper, Section VI](https://arxiv.org/pdf/2611.40684v1#page=8). |
| [30–32](../Challenge.lean#L30-L32) | Every pair differs by an integer multiple of $2\pi$. Each pair may use its own integer. See [41–42](../lean/KuramotoCore.lean#L41-L42). |
| [34–37](../Challenge.lean#L34-L37) | `UniversalSynchronization` quantifies over all sizes at least two, all graphs at or above the threshold and all local minima on them. See [45–47](../lean/KuramotoCore.lean#L45-L47). |
| [39–42](../Challenge.lean#L39-L42) | A lower-bound witness is a finite qualifying graph together with a nonsynchronous local minimum. See [50–52](../lean/KuramotoCore.lean#L50-L52). |
| [44–46](../Challenge.lean#L44-L46) | The infimum is over all real universal thresholds, as in the static paper. [CriticalThreshold 36–51](../lean/CriticalThreshold.lean#L36-L51) defines the set and proves it nonempty and bounded below. |
| [48–61](../Challenge.lean#L48-L61) | [S7Algebra](../lean/S7Algebra.lean#L7-L12) and [ExplicitCandidate](../lean/ExplicitCandidate.lean#L6-L10) give the degree-eight polynomial in $q$, its cut in $[0,1]$ and $(4+2q)/(7+q)$. See [Section III.C, equations (10)–(12)](https://arxiv.org/pdf/2610.21271v2#page=5). |
| [63–66](../Challenge.lean#L63-L66) | The polynomial in the threshold itself appears in [Appendix A.3, (C2)](https://arxiv.org/pdf/2610.21271v2#page=11). [CandidatePolynomial](../lean/CandidatePolynomial.lean#L6-L62) verifies the change of variable and a narrower isolating interval. |

The auxiliary augmented fraction $(\delta+1)/n$ exceeds or equals the original one because the difference is $(n-1-\delta)/(n(n-1))$. See [Appendix A.1, (A2)](https://arxiv.org/pdf/2611.40684v1#page=11). This does not change the ratio in the quantified statement.

## Check the conclusions

| Challenge lines | Proof used by [Solution.lean](../Solution.lean) |
|---|---|
| [74–77](../Challenge.lean#L74-L77) | The unconditional equality in [Round12Exact](../lean/Round12Exact.lean#L8-L12). |
| [79–82](../Challenge.lean#L79-L82) | [ThresholdAttainment](../lean/ThresholdAttainment.lean) identifies precisely which thresholds work, including the endpoint. |
| [84–87](../Challenge.lean#L84-L87) | [S7AlgebraicLower](../lean/S7AlgebraicLower.lean) gives an actual finite witness for each smaller threshold. |
| [89–92](../Challenge.lean#L89-L92) | [ThresholdAttainment](../lean/ThresholdAttainment.lean) establishes synchronization at the infimum. |
| [94–98](../Challenge.lean#L94-L98) | [CandidatePolynomial](../lean/CandidatePolynomial.lean#L58-L62) isolates the unique zero independently of any graph quantifier. |
| [100–109](../Challenge.lean#L100-L109) | `threshold_spec` supplies the same root for the infimum, uniqueness, universal guarantees above it and finite counterexamples below it. |

The scalar depends only on real arithmetic and a supremum of a polynomial sublevel set. No graph, synchronization threshold or unknown optimizing phase occurs in that definition. The two explicit threshold directions also rule out a vacuous interpretation of the infimum. The [original independent statement review](../evidence/final_fidelity.md) returned **PASS** for fidelity and non-circularity. It reviewed the underlying equality before these wrappers were added.

The [dynamical paper, Section I and equation (4)](https://arxiv.org/pdf/2612.02130v1#page=2) asks about convergence for almost every initial condition on the phase torus. It gives the distinct bound $\mu_0\le\mu_g\le0.717$. The formalization makes no claim about the volume of attraction basins.
