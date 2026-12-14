# External premises of the dynamical threshold

The complete interface is [CitedTheorems.lean](lean/CitedTheorems.lean). The headline is an implication with two explicit hypotheses. Printing its kernel dependencies cannot discharge either hypothesis. The quotes below retain the published notation. In both comparisons an orthonormal basis identifies a finite-dimensional real inner product space isometrically with Euclidean space, preserving analyticity, gradients and lengths. Dimension zero is immediate.

## 1. Local gradient inequality

A. Haraux, *Positively homogeneous functions and the Łojasiewicz gradient inequality*, Annales Polonici Mathematici **87** (2005), 165–174, [Theorem 0.2, p. 165, equation (0.3)](https://www.impan.pl/shop/publication/transaction/download/product/84782#page=1), reporting Łojasiewicz's theorem. For a real analytic \(F\) on an open Euclidean domain and a critical point \(a\), the theorem gives \(\theta\in(0,1/2)\) and \(\eta>0\) with

> \(\forall u\in U,\ \|u-a\|\le\eta\ \Rightarrow\ \|\nabla F(u)\|\ge |F(u)-F(a)|^{1-\theta}.\)

~~~lean
def Lojasiewicz : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) (g : E → E), AnalyticOnNhd ℝ V Set.univ →
    (∀ x, HasGradientAt V (g x) x) → ∀ p, g p = 0 →
    ∃ a c r : ℝ, 0 < a ∧ a < 1 ∧ 0 < c ∧ 0 < r ∧
    ∀ z, ‖z - p‖ < r → c * |V z - V p| ^ (1 - a) ≤ ‖g z‖
~~~

Use \(U=E,\ F=V,\ p=a\), and choose Lean's parameters \((a,c,r)=(\theta,1,\eta)\). The smaller open ball, wider allowed exponent interval and free multiplier weaken the requirement. No boundedness, convergence or uniform exponent is assumed. [ConvergenceBounds](lean/ConvergenceBounds.lean), [ConvergenceLength](lean/ConvergenceLength.lean) and [Convergence](lean/Convergence.lean) prove the compact uniform estimate, tail control and convergence. [AnalyticOrbit](lean/AnalyticOrbit.lean) applies this once to the actual negative gradient using [SmoothEnergy](lean/SmoothEnergy.lean) and [SmoothCompact](lean/SmoothCompact.lean). Only representatives of the energy and gradient norm need lie in a compact set.

## 2. Limit of radial directions

K. Kurdyka, T. Mostowski and A. Parusiński, *Proof of the gradient conjecture of R. Thom*, [Annals of Mathematics (2) **152** (2000), 763–792](https://doi.org/10.2307/2661354), [Theorem 7.1, pp. 781–782](https://emis.de/ft/50758#page=19). For a real analytic germ and radial projection \(\tilde x=x/|x|\), the authors state

> “Let \(x(s)\) be a trajectory of \(\nabla f/|\nabla f|\), \(x(s)\to0\) as \(s\to s_0\). … Then \(\tilde x(s)\) is of finite length.”

~~~lean
def LimitingSecants : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) (g : E → E), AnalyticOnNhd ℝ V Set.univ →
    (∀ x, HasGradientAt V (g x) x) → g 0 = 0 →
    ∀ X : ℝ → E, X 0 ≠ 0 → (∀ t : ℝ, 0 ≤ t → HasDerivAt X (-g (X t)) t) →
    Tendsto X atTop (𝓝 0) →
    ∃ e : E, ‖e‖ = 1 ∧ Tendsto (fun t => ‖X t‖⁻¹ • X t) atTop (𝓝 e)
~~~

Take \(f=V(0)-V\) near zero. Its gradient is \(-g\). By analytic local uniqueness in both time directions, a trajectory meeting a critical point at a finite time is constant. The assumptions on \(X(0)\) and the limit exclude this. Reparametrize a tail by \(s(t)=\int_T^t\|g(X(u))\|\,du\), strictly increasing. This gives the normalized ascending equation. The local gradient inequality from item 1 ensures a finite endpoint for this parameter if required. Indeed \(W=V(X)-V(0)>0\), \(W'=-\|g\|^2\), so \(-(W^a)'\ge ac\|g\|\) on the tail. This argument explains the published theorem's parametrization and adds no new hypothesis. A finite-length radial curve is Cauchy at its endpoint and its limit has norm one. Returning to time \(t\) preserves this limit. The Lean conclusion asks only for the limit. The translation to an arbitrary critical point and the application to the concrete field are proved in [AnalyticSecants](lean/AnalyticSecants.lean).

## What is internal

[Details of the ODE construction](lean/SmoothODE.lean) use Mathlib Picard–Lindelöf and uniqueness estimates on finite intervals. [SmoothField](lean/SmoothField.lean) proves the field bounds, flow law and Lipschitz inverse-time null pullbacks. [SmoothTime](lean/SmoothTime.lean) proves analytic regularity of the field and smoothness in time. The proof does not require differentiability of the solution map in its initial value. [AnalyticFlow](lean/AnalyticFlow.lean) uses this construction directly. Neither graph theorem, any numerical exclusion, nor the transfer of null sets is a literature premise. The lower bound uses neither premise.
