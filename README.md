# Mean-Field Error Bounds for Random Batch Particle Systems with Signal-Dependent Diffusion

**Authors:** Jingyuan HU, Yueying YANG, Zhiwen ZHANG and Li CHEN

Copyright © 2026 Jingyuan HU, Yueying YANG, Zhiwen ZHANG and Li CHEN.

If you use this Lean formalization in your research, please cite the version you used. [Citation metadata](CITATION.cff)

## 1. From the continuum equation to random-batch particles

A population of diffusing particles produces a signal that changes how fast the particles diffuse. Let *u* be its probability density in Euclidean space of dimension d ≥ 2. At time *t* and position *x*, the signal *v* is the spatial average of a scalar potential *K* against the current density. Given an initial probability density u₀ and a response function *g*, the continuum equation is

$$
\begin{aligned}
v_t(x) &= (K\ast u_t)(x) = \int_{\mathbb{R}^d} K(x-y)u_t(y)\mathrm{d}y,\\
\partial_t u_t &= \Delta\big[(1+g(v_t))u_t\big], & u(0,\cdot)&=u_0.
\end{aligned}
$$

Here Δ is the spatial Laplacian. The diffusion coefficient in the density equation determines the Brownian amplitude *A* in the particle equation through

$$
A(v)=\sqrt{2(1+g(v))}.
$$

The theorem covers two cases. In the first, the response is the exponential function g(v) = exp(−v). In the second, g may be any nonnegative, globally bounded Lipschitz function. Section 2 gives the kernel assumptions for each case.

**Fully interacting particles.** Let *N* be the particle count. Each particle starts at ξᵢ and is driven by Wᵢ. The initial positions are independent with common density u₀. The drivers are independent standard Brownian motions in dimension *d*, independent of the initial positions. Particle *i* samples the signal at its position by averaging over the other N − 1 particles. With the original potential its formal equation is

$$
dX_i(t)=A\left(\frac{1}{N-1}\sum_{k\ne i}K\big(X_i(t)-X_k(t)\big)\right)dW_i(t),
 X_i(0)=\xi_i.
$$

**Random-batch method (RBM).** Choose a batch size *p* dividing *N*, with 2 ≤ p ≤ N, and a refresh interval τ > 0. At times 0, τ, 2τ, …, draw independent uniform partitions into batches of size *p*, independently of the initial positions and Brownian paths. Write Bₜ(i) for the batch containing label *i* at time *t*. Positions evolve continuously across refreshes. The formal batch equation is

$$
d\widetilde X_i(t)=A\left(\frac{1}{p-1}
\sum_{k\in B_t(i)\setminus\{i\}}K\big(\widetilde X_i(t)-\widetilde X_k(t)\big)\right)dW_i(t),
 \widetilde X_i(0)=\xi_i.
$$

Evaluating all signals now takes N(p − 1) directed pair evaluations. Full interaction takes N(N − 1).

**Smoothed RBM.** The theorem uses a smooth, nonnegative function *j* supported in the unit ball with integral one. Its smoothing length ε decreases with the particle count at an algebraic rate set by β > 0,

$$
\varepsilon=N^{-\beta},
 K^\varepsilon(x)=\int_{\mathbb{R}^d}j(z)K(x-\varepsilon z)\mathrm{d}z.
$$

The process in the error estimate solves

$$
\begin{aligned}
d\widetilde X_i^\varepsilon(t)
&=A\left(\frac{1}{p-1}\sum_{k\in B_t(i)\setminus\{i\}}
K^\varepsilon\big(\widetilde X_i^\varepsilon(t)-\widetilde X_k^\varepsilon(t)\big)\right)dW_i(t),\\
\widetilde X_i^\varepsilon(0)&=\xi_i.
\end{aligned}
$$

## 2. The mean-field comparison and the trajectory bound

Smooth the continuum potential at the **same length ε**. Its deterministic signal and density satisfy

$$
\begin{aligned}
v_t^\varepsilon &= K^\varepsilon\ast u_t^\varepsilon,\\
\partial_t u_t^\varepsilon &= \Delta\big[(1+g(v_t^\varepsilon))u_t^\varepsilon\big],
&u^\varepsilon(0,\cdot)&=u_0.
\end{aligned}
$$

Couple each RBM particle to a mean-field particle using the **same initial position and Brownian motion**. The mean-field particle evaluates the continuum signal at its own position,

$$
d\overline X_i^\varepsilon(t)
=A\big(v_t^\varepsilon(\overline X_i^\varepsilon(t))\big)dW_i(t),
 \overline X_i^\varepsilon(0)=\xi_i.
$$

The reference paths are independent across labels and independent of the batch draws. At each time their positions are i.i.d. with the continuum density at that time. Within a coupled pair, the path difference is the stochastic integral of the difference between the two Brownian amplitudes against their shared driver. [Coupled equations](SignalDiffusion/Model.lean) · [Displacement identity](SignalDiffusion/Synchronous.lean)

**Theorem (uniform trajectory error).** Fix a time horizon T > 0 and a batch growth exponent 0 < ρ ≤ 1. Assume the kernel and solution hypotheses below with a common reference density bound *D*. For a fixed c > 0 the batch size must satisfy

$$
p-1\ge cN^\rho.
$$

First choose the smoothing exponent β, then the accuracy exponent α. In dimensions two and three the two choices are independent,

$$
0<\beta<\frac{\rho}{2}, 0<\alpha<\frac{\rho}{2}.
$$

In dimensions d ≥ 4, choose

$$
0<\beta<\frac{\rho}{d-1}.
$$

The selected value of β then determines the upper bound for α,

$$
0<\alpha<
\begin{cases}
\displaystyle\frac{\rho-(d-4)\beta}{2} & 0<\beta\le\rho/d,\\
\rho-(d-2)\beta & \rho/d<\beta<\rho/(d-1).
\end{cases}
$$

For every probability decay exponent γ > 0 there exist a positive constant and an integer N₀ such that, for every admissible particle count N ≥ N₀, every admissible batch size and **every refresh interval τ > 0**,

$$
\mathbb{P}\left(
\sup_{0\le t\le T}\max_{1\le i\le N}
\left|\widetilde X_i^\varepsilon(t)-\overline X_i^\varepsilon(t)\right|
\ge N^{-\alpha}\right)
\le C_{\gamma}N^{-\gamma}.
$$

The norm is Euclidean. The probability includes the initial positions, Brownian paths and batch draws. For fixed model parameters, *c*, *D* and γ, the same constants apply when τ is fixed and when it shrinks with *N*. The constants can depend on *T*, the response and the potential strength. [Exponent ranges](SignalDiffusion/Exponents.lean) · [Theorem](SignalDiffusion/ResponseTheorem.lean)

**Kernel hypotheses.** Both response classes cover every scalar potential *K* that is bounded below, continuously differentiable away from the origin, and bounded together with its gradient for |x| ≥ 1. Near the origin, write r = |x|. For some constant C > 0 the following bounds must hold throughout 0 < r ≤ 1.

$$
\begin{aligned}
|\nabla K(x)|&\le Cr^{1-d},\\
|K(x)|&\le
\begin{cases}
C(1+|\log r|) & d=2,\\
Cr^{2-d} & d\ge3.
\end{cases}
\end{aligned}
$$

The theorem also covers the **unscreened planar Newtonian potential** with the normalization in Section 3. In this case every positive integer moment of the initial distribution must be finite. Each order may have its own bound. The allowed strength χ depends on the response.

| Response | Range proved for the unscreened planar potential |
| --- | --- |
| Nonnegative, globally bounded and Lipschitz | Every fixed χ > 0 |
| Exponential | 0 < χ ≤ 4π, including the endpoint |

If the **potential itself** is globally bounded and Lipschitz, a separate corollary allows the two-dimensional exponent range in every dimension d ≥ 2, for either response. [Kernel hypotheses and Lipschitz corollary](SignalDiffusion/ResponseTheorem.lean)

**Solution hypotheses.** The theorem takes as input continuous adapted solutions of the two coupled stochastic equations on [0, T]. Lean encodes the continuum input through the reference equation and its deterministic one-time densities. The densities are jointly measurable in time and space, are nonnegative, integrate to one and give a well-defined signal. All systems under comparison share the bound

$$
\sup_{0\le t\le T}\|u_t^\varepsilon\|_{L^\infty(\mathbb{R}^d)}\le D.
$$

In `SolvesIto` the coefficients are pathwise square integrable in time. Their dyadic left-endpoint approximations converge in probability in the time-square norm. The corresponding stochastic sums converge in probability to the particle displacement. The dyadic grid defines the stochastic integral for any choice of refresh interval. [Solution and integration hypotheses](SignalDiffusion/Model.lean)

## 3. Checking the Newtonian and screened Newtonian potentials

In both examples *K* is the scalar Green function multiplied by a fixed strength χ > 0. The formulas below apply away from the origin.

**Newtonian potential.** For the inverse of the negative Laplacian in dimensions d ≥ 3, the potential is

$$
K(x)=\frac{\chi\Gamma(d/2-1)}{4\pi^{d/2}}|x|^{2-d}.
$$

Here Γ is the gamma function. `newton_envelope` proves the bounded-below kernel hypothesis from Section 2 for every fixed χ > 0. In dimension two the formalization uses

$$
K(x)=-\frac{\chi}{2\pi}\log|x|.
$$

This potential tends to minus infinity at large distances. Because the density has mass one, adding a constant to the potential shifts the signal by that same constant. This changes the Brownian amplitude for the exponential response whenever the shift is nonzero. For a general bounded Lipschitz response, the amplitude **can** change. A constant response gives the same amplitude after every shift. For the displayed normalization, `uniform_planar_newton` includes χ = 4π for the exponential response, and `uniform_bounded_response_planar` allows every fixed χ > 0 for bounded Lipschitz responses. [Newtonian kernel](SignalDiffusion/Kernels.lean) · [Exponential response](SignalDiffusion/MainTheorem.lean) · [Bounded Lipschitz response](SignalDiffusion/BoundedResponsePlanar.lean)

**Screened Newtonian potential.** The Green function of the inverse of I − Δ, where *I* is the identity operator, gives the following potential in all dimensions d ≥ 2,

$$
K(x)=\chi\int_0^\infty e^{-s}(4\pi s)^{-d/2}
\exp\left(-\frac{|x|^2}{4s}\right)\mathrm{d}s.
$$

`screened_envelope` proves the bounded-below kernel hypothesis, including in dimension two. Both response classes therefore admit every fixed positive strength in the planar screened case under the first class's initial-law assumptions. [Screened kernel](SignalDiffusion/Screened.lean) · [Bounded-below potentials](SignalDiffusion/BoundedBelowTheorem.lean)

To inspect the definitions and the types of their proofs, run the following in PowerShell from the `RBM_SignalDiffusion` directory.

```powershell
lake build SignalDiffusion.ResponseTheorem
@'
import SignalDiffusion.ResponseTheorem
open SignalDiffusion
#print ResponseKernelHypothesis
#print BoundedLipschitzResponse
#print BoundedResponseKernel
#print KernelHypothesis
#print NewtonianEnvelope
#check newton_envelope
#check screened_envelope
#check planar_newton_hypothesis
#check uniform_planar_newton
#check uniform_bounded_response_planar
'@ | lake env lean --stdin
```

## 4. Checking the theorem statement and the proof

**Match the statement to the equations.** In VS Code, open `uniform_trajectory_for_response` and follow its definitions with F12. `SequentialRateWindow` gives the exponent choices above. `sequentialRateWindow_iff` proves their equivalence to the rate condition used in the proof, including the boundary β = ρ/d. In `UniformTrajectory` the constants are chosen before the particle count, batch size, refresh interval and coupled solution. The event `hit` asks whether any label reaches the threshold at any time in [0, T]. Continuity on a compact interval and the finite number of labels identify this with the supremum event in Section 2. The fields `Coupling.particle_eq` and `Coupling.reference_eq` specify the two signals and their common Brownian driver. [Main theorem](SignalDiffusion/ResponseTheorem.lean) · [Quantifiers](SignalDiffusion/Statement.lean) · [Equations and event](SignalDiffusion/Model.lean)

**Read the independent statement checks.** The audit checks the type of `paper_theorem` and writes out its probability event and exponent conditions. For the planar logarithm with bounded Lipschitz response, it spells out the bound for arbitrary positive strength and expands both diffusion amplitudes. The trajectory proof stops at the first threshold crossing and bounds the probability by a high moment of the stopped displacement. For the planar logarithm, propagated moments of the reference positions control the sampling errors for the batch signal and its slope. [Audit](checks/Audit.lean) · [First-crossing estimate](SignalDiffusion/Stopping.lean) · [Planar batch estimates](SignalDiffusion/PlanarConcentration.lean)

**Build and replay the proof.** Keep `RBM_SignalDiffusion` and `RBM_MeanField` in the same parent directory. The latter supplies shared definitions for the random batches and probability estimates. From `RBM_SignalDiffusion` run

```powershell
lake build
lake env leanchecker -v SignalDiffusion.ResponseTheorem
lake env lean checks/Audit.lean
```

The first command builds the library. The second replays the main theorem module against its compiled imports and normally prints `replaying SignalDiffusion.ResponseTheorem`. The third checks the audit. Each command should exit with code 0, which PowerShell exposes immediately afterward as `$LASTEXITCODE`. The expected axiom report for the general theorem is

```
'SignalDiffusion.uniform_trajectory_for_response' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A proof placeholder in its dependency chain would add `sorryAx` and cause the audit to fail. The assumptions on the coupled solutions and their reference densities are arguments of the theorem. [Audit source](checks/Audit.lean)

## 5. References and contribution of this project

Lukas Bol and Li Chen study a fully interacting, two-dimensional signal-dependent Keller–Segel system with algebraic mollification and prove convergence in probability of its particle trajectories. [Mean-field derivation of a two-dimensional signal-dependent parabolic-elliptic Keller-Segel system in algebraic scaling](https://arxiv.org/abs/2605.15718)

Qian Guo, Jie He and Lei Li study random-batch approximation for McKean–Vlasov equations with interaction in the diffusion coefficient. They give an error estimate for an explicit numerical approximation. [Convergence analysis of an explicit method and its random batch approximation for the McKean-Vlasov equations with non-globally Lipschitz conditions](https://arxiv.org/abs/2305.18054)

This project bounds the continuous-time random-batch trajectory error for singular signal potentials. One probability bound covers all particle labels and all times up to *T*, uniformly over refresh intervals. For the unscreened planar logarithm with exponential response, propagated position moments control the diffusion amplitude far from the origin. With bounded Lipschitz response the amplitude is already bounded, and position moments control sampling of the logarithmic signal for every fixed positive strength. [Exponential response](SignalDiffusion/PlanarSource.lean) · [Bounded response](SignalDiffusion/BoundedResponsePlanar.lean) · [Uniform trajectory theorem](SignalDiffusion/ResponseTheorem.lean)

**Tool use.** OpenAI Codex assisted with writing the Lean formalization and drafting the documentation.
