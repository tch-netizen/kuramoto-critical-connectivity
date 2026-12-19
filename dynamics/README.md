# Dynamical critical connectivity for the Kuramoto model

Lean 4 proof that the dynamical critical connectivity equals mu0, and that Lebesgue-almost every initial condition synchronizes at mu0 itself. The only cited premises are the Lojasiewicz gradient inequality and the Kurdyka–Mostowski–Parusinski limiting-secant theorem (Annals of Math. 2000), stated in dynamics/lean/CitedTheorems.lean. They are hypotheses of the headline theorem, not Lean axioms.

## Statement

Part II of [Huang's paper](https://arxiv.org/abs/2612.29420) gives the dynamical argument. Start with [DynamicalChallenge.lean](lean/DynamicalChallenge.lean). This one-page statement defines the equation, synchronization, the threshold and the algebraic constant $\mu_0 = 0.69290770636958636\ldots$. For every finite simple graph with $n\ge 2$ vertices and minimum degree $\delta(G)\ge\mu_0(n-1)$, the following holds for Lebesgue-almost every initial phase vector $\theta$ in the full space $\mathbb R^n$.

* A classical forward solution from $\theta$ exists.
* All forward solutions from that same $\theta$ converge in $\mathbb R^n$ to a common vector $p$. Its coordinates agree modulo $2\pi$.

For every $\tau<\mu_0$, [SevenBasin.lean](lean/SevenBasin.lean) gives a graph with $\delta(G)\ge\tau(n-1)$ and an open set of positive Lebesgue measure whose trajectories converge to nonsynchronous limits. This lower bound uses neither cited premise.

[ChallengeMatch.lean](lean/ChallengeMatch.lean) proves by reflexivity (`rfl`) that the definitions and full statement agree with those used in the proof. [DynamicalSolution.lean](lean/DynamicalSolution.lean) applies [the headline theorem](lean/Headline.lean) directly to that statement.

## Relation to prior work

Kevin P. O'Keeffe introduced the seven-cluster construction approaching $\mu_0$ in [arXiv:2610.21271](https://arxiv.org/abs/2610.21271). He proved the upper bound $0.717$ for local minima in [arXiv:2611.40684](https://arxiv.org/abs/2611.40684) and for almost-everywhere synchronization in [arXiv:2612.02130](https://arxiv.org/abs/2612.02130).

At $0.717$, O'Keeffe reduced the analysis of degenerate square saddles to three relative corner shifts. At $\mu_0$, a corner can split into several connected components. After removing common rotation, we test the third variation in every neutral direction and compare trajectories. This proves that the nonsynchronous square equilibria together attract a set of measure zero on any connected graph.

O'Keeffe independently proved both thresholds equal $\mu_0$ by a different method in [*The critical connectivity of Kuramoto networks is 0.6929077...*](https://arxiv.org/abs/2612.25900) (Starling Research Institute, 2026, arXiv:2612.25900).

## What the proof uses

[CitedTheorems.lean](lean/CitedTheorems.lean) defines two general propositions about analytic gradient flows in finite-dimensional real inner product spaces. [AnalyticOrbit.lean](lean/AnalyticOrbit.lean) uses the gradient inequality to prove convergence. [AnalyticSecants.lean](lean/AnalyticSecants.lean) uses the limiting-secant theorem to control the direction of approach to an equilibrium. [PhaseLift.lean](lean/PhaseLift.lean) lifts the exceptional null set from mean-zero coordinates to the full phase space. See the [premise audit](PREMISES_AUDIT.md) and [adversarial review](ADVERSARIAL_REVIEW.md) for the comparison with the literature and the scope of the formal proof.

The graph argument needs to handle stationary points with positive semidefinite Hessian. [FlatInputs.lean](lean/FlatInputs.lean) proves the replacement inputs for a hypothetical such point whose phases fail to synchronize after multiplication by four. [FlatRecheck.lean](lean/FlatRecheck.lean) invokes [FlatTransport.lean](lean/FlatTransport.lean) to rename constants in the affected static declarations' types and proof terms. Lean's kernel checks every new declaration through `Lean.addDecl`. [FlatFinish.lean](lean/FlatFinish.lean) rules out such a point at the degree bound without either analytic premise.

## Verify from source

Use the [repository prerequisites](../README.md#verify-from-source) and run these commands from the repository root.

```sh
python3 scripts/verify_dynamics.py --hashes-only
python3 scripts/verify_dynamics.py --jobs 2
```

The first command checks both releases' manifests and scans the dynamical sources without compiling Lean. The literal scan includes comments. One English comment in [SquareBasin.lean](lean/SquareBasin.lean) was rephrased for this check. The proof code is unchanged.

The second command builds the static library automatically if its compiled objects are absent, then compiles all 60 dynamical modules. The verifier requires the following five `#print axioms` reports to list exactly `[propext, Classical.choice, Quot.sound]`.

| Declaration | What it establishes |
| --- | --- |
| `Dynamics.Quarter.exact_dynamic_threshold` | The threshold equals $\mu_0$ and is attained. |
| `Dynamics.Challenge.solution` | The standalone statement holds with its two hypotheses. |
| `Dynamics.Quarter.lowerFamily_mu0` | Every lower threshold admits a nonsynchronous witness. |
| `Dynamics.Quarter.flatTransfer_mu0` | Multiplying the phases of each qualifying stationary point by four gives synchrony. |
| `Dynamics.Quarter.universalDynamics_iff_mu0_le` | The admissible thresholds form $[\mu_0,\infty)$. |

[AXIOMS.txt](AXIOMS.txt) records the axiom reports. These reports describe kernel dependencies. The two analytic hypotheses remain explicit arguments of the headline theorem and are unproved in this development.
