module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution

/-! # Challenge: Mayer's cluster and virial expansions

A classical gas of particles with a repulsive pair interaction: the expansion of the logarithm of
the partition function in powers of the activity, with the integrals over connected graphs as
coefficients, and the expansion of the pressure in powers of the density, with the integrals over
two-connected graphs. After

* J. E. Mayer, *The statistical mechanics of condensing systems. I*, J. Chem. Phys. 5 (1937), 67-73;
* J. E. Mayer and M. G. Mayer, *Statistical Mechanics*, John Wiley and Sons, New York, 1940, Chapter
  13.

## Conventions

* The particles are at points of a commutative group `X` with a translation invariant measure `μ`:
  the space `Fin D → ℝ`, or the periodic cube `Fin D → AddCircle L` of side `L`. A
  `RepulsiveInteraction X` is Mayer's function `h = exp (-u / kT) - 1` of an even potential
  `0 ≤ u ≤ ∞`, with values in `[-1, 0]`.
* `configIntegral μ N` is `Z_N = ∫ exp (-U / kT)` over the positions of `N` particles,
  `partitionFunction μ z` is `Ξ (z) = ∑ Z_N z^N / N!`.
* `clusterIntegral μ n` and `irreducibleIntegral μ n` are the integrals of the sums over the
  connected and the two-connected graphs on `n + 1` particles, one of them at the origin; `D_k`
  stands for `irreducibleIntegral μ (k - 1)`, which is `(k - 1)!` times Mayer's `β_{k-1}`. The graph
  with one edge is two-connected on its two points.
* `pressure μ z` and `density μ z` are the sums of the series in the activity for the pressure
  divided by `kT` and for the density; `partitionSeries`, `pressureSeries` and `densitySeries` are
  the formal power series, and `virialSeries` is `ρ - ∑_{k ≥ 2} (k - 1) / k! D_k ρ^k`.
* `strength μ` is `C = ∫ |h|`. `IsPeriodization h h'` says that `h'` is the interaction `h` on the
  periodic cube.
* For real numbers Lean has `x / 0 = 0` and `log 0 = 0`. The sum of a series that does not converge
  absolutely and the integral of a function that is not integrable are `0`. So `pressure`, `density`
  and the integrals over graphs have their meaning where the series converge and the functions are
  integrable; the statements assume that `h` is integrable, or it is so because the volume or the
  range is finite.

## Statements

* `pairProd_eq_sum_weight`: the product over the pairs as a sum over graphs, which ties the
  definition of the weights to the integrand of `Z_N`.
* `mayer_first`, `mayer_second`: Mayer's two theorems, as identities of formal power series.
* `log_partitionFunction`: the expansion in the activity as a convergent series, for `0 ≤ z` and
  `e C z < 1`.
* `virial_remainder`, `virial_convergence`: the virial expansion at small activities, with a
  remainder of every order and as a convergent series.
* `exists_periodization`: an interaction of finite range has a periodization on every large enough
  periodic cube.
* `grandCanonical_limit`, `virial_expansion`: the limit of large systems, for interactions of finite
  range. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

open Finset MeasureTheory

namespace SimpleGraph

variable {V : Type*}

/-- `G` is a graph on the points of `S`, and connects them. -/
def IsConnectedOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ ⦃x y⦄, G.Adj x y → x ∈ S) ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, G.Reachable x y

/-- `G` is a graph on the points of `S`, which are at least two, and it connects them and remains
connected on the other points when any one of them is removed. The graph with one edge is
two-connected on its two points. -/
def IsTwoConnectedOn [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  2 ≤ #S ∧ G.IsConnectedOn S ∧ ∀ v ∈ S, (G.deleteIncidenceSet v).IsConnectedOn (S.erase v)

variable [Fintype V] {R : Type*} [CommRing R]

open scoped Classical in
/-- The weight of a graph: the product of the weights of its edges. -/
noncomputable def weight (f : Sym2 V → R) (G : SimpleGraph V) : R := ∏ e ∈ G.edgeFinset, f e

open scoped Classical in
/-- The sum of the weights of the connected graphs on `S` (the Ursell function of the points of
`S`). -/
noncomputable def connSum (f : Sym2 V → R) (S : Finset V) : R :=
  ∑ G : SimpleGraph V with G.IsConnectedOn S, G.weight f

variable [DecidableEq V]

open scoped Classical in
/-- The sum of the weights of the two-connected graphs on `S`. -/
noncomputable def twoConnSum (f : Sym2 V → R) (S : Finset V) : R :=
  ∑ G : SimpleGraph V with G.IsTwoConnectedOn S, G.weight f

/-- The product of `1 + f e` over the pairs `e` of two different points of `S`. -/
def pairProd (f : Sym2 V → R) (S : Finset V) : R := ∏ e ∈ S.sym2 with ¬ e.IsDiag, (1 + f e)

end SimpleGraph

/-- Mayer's function of a repulsive pair interaction that is invariant under translations. -/
structure RepulsiveInteraction (X : Type*) [AddCommGroup X] [MeasurableSpace X] where
  /-- The function of the difference of the positions. -/
  toFun : X → ℝ
  /-- The interaction is symmetric in the two particles. -/
  map_neg' : ∀ x, toFun (-x) = toFun x
  /-- The function is measurable. -/
  measurable' : Measurable toFun
  /-- The function is at least `-1`, the value for an infinite potential. -/
  neg_one_le' : ∀ x, -1 ≤ toFun x
  /-- The potential is nonnegative. -/
  nonpos' : ∀ x, toFun x ≤ 0

namespace RepulsiveInteraction

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X]

instance : FunLike (RepulsiveInteraction X) X ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

variable (h : RepulsiveInteraction X)

@[simp] theorem map_neg (x : X) : h (-x) = h x := h.map_neg' x

/-- The weight `h (x i - x j)` of the edge between the particles `i` and `j`. -/
def edge {V : Type*} (x : V → X) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ h (x i - x j), fun i j ↦ by
    beta_reduce; rw [← h.map_neg, neg_sub]⟩

variable (μ : Measure X)

/-- The configuration integral: the integral of `∏_{i<j} (1 + h (x i - x j))`, that is of
`exp (-U / kT)`, over the positions of `N` particles. -/
noncomputable def configIntegral (N : ℕ) : ℝ :=
  ∫ x : Fin N → X, SimpleGraph.pairProd (h.edge x) univ ∂Measure.pi fun _ ↦ μ

/-- The integral of the sum over the connected graphs on `n + 1` particles, the first of them at the
origin. -/
noncomputable def clusterIntegral (n : ℕ) : ℝ :=
  ∫ y : Fin n → X, SimpleGraph.connSum (h.edge (Fin.cons 0 y : Fin (n + 1) → X)) univ
    ∂Measure.pi fun _ ↦ μ

/-- The integral of the sum over the two-connected graphs on `n + 1` particles, the first of them at
the origin: `n!` times Mayer's irreducible integral `β_n`. -/
noncomputable def irreducibleIntegral (n : ℕ) : ℝ :=
  ∫ y : Fin n → X, SimpleGraph.twoConnSum (h.edge (Fin.cons 0 y : Fin (n + 1) → X)) univ
    ∂Measure.pi fun _ ↦ μ

/-- The integral of `|h|`: for hard bodies, the volume that a body excludes for the centre of
another. -/
noncomputable def strength : ℝ := ∫ x, |h x| ∂μ

open PowerSeries in
/-- The grand partition function `∑ Z_N z^N / N!`, as a formal power series in the activity. -/
noncomputable def partitionSeries : ℝ⟦X⟧ := .mk fun N ↦ h.configIntegral μ N / N.factorial

open PowerSeries in
/-- The series `∑_{n ≥ 1} c_n z^n / n!` of the pressure in powers of the activity, with `c_n` the
integral over the connected graphs on `n` points, one of them fixed. -/
noncomputable def pressureSeries : ℝ⟦X⟧ :=
  .mk fun n ↦ if n = 0 then 0 else h.clusterIntegral μ (n - 1) / n.factorial

open PowerSeries in
/-- The series `∑_{n ≥ 1} n c_n z^n / n!` of the density in powers of the activity. -/
noncomputable def densitySeries : ℝ⟦X⟧ :=
  .mk fun n ↦ if n = 0 then 0 else h.clusterIntegral μ (n - 1) / (n - 1).factorial

open PowerSeries in
/-- The virial series `ρ - ∑_{k ≥ 2} (k - 1) / k! D_k ρ^k` of the pressure in powers of the
density. -/
noncomputable def virialSeries : ℝ⟦X⟧ :=
  .mk fun k ↦ if k = 0 then 0 else if k = 1 then 1 else
    -((k - 1 : ℝ) / k.factorial * h.irreducibleIntegral μ (k - 1))

/-- The pressure divided by `kT`, as a function of the activity. -/
noncomputable def pressure (z : ℝ) : ℝ :=
  ∑' n : ℕ, h.clusterIntegral μ n / (n + 1).factorial * z ^ (n + 1)

/-- The density, as a function of the activity. -/
noncomputable def density (z : ℝ) : ℝ :=
  ∑' n : ℕ, h.clusterIntegral μ n / n.factorial * z ^ (n + 1)

/-- The grand partition function `∑ Z_N z^N / N!` in a finite volume. -/
noncomputable def partitionFunction (z : ℝ) : ℝ :=
  ∑' N : ℕ, h.configIntegral μ N / N.factorial * z ^ N

variable {D : ℕ}

/-- `hL` is the interaction `h` on the periodic cube of side `L`: its value at a point of the cube
of side `L` centred at the origin is that of `h`. -/
def IsPeriodization {L : ℝ} (h : RepulsiveInteraction (Fin D → ℝ))
    (hL : RepulsiveInteraction (Fin D → AddCircle L)) : Prop :=
  ∀ x : Fin D → ℝ, (∀ k, |x k| ≤ L / 2) → hL (fun k ↦ (x k : AddCircle L)) = h x

end RepulsiveInteraction

-- END SHARED DEFINITIONS

namespace MayerExpansionChallenge

open Finset MeasureTheory Filter Topology RepulsiveInteraction

section Graphs

/-- **The sum over all graphs**: the product of `1 + f e` over the pairs of points of `S` is the sum
of the weights of the graphs whose edges join points of `S`. -/
theorem pairProd_eq_sum_weight {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    (f : Sym2 V → R) (S : Finset V)
    [DecidablePred fun G : SimpleGraph V ↦ ∀ ⦃x y⦄, G.Adj x y → x ∈ S] :
    SimpleGraph.pairProd f S =
      ∑ G : SimpleGraph V with ∀ ⦃x y⦄, G.Adj x y → x ∈ S, G.weight f := by
  sorry

end Graphs

section Series

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
  (h : RepulsiveInteraction X) (μ : Measure X) [SigmaFinite μ] [μ.IsAddLeftInvariant]

/-- **Mayer's first theorem**, for a finite volume: `Ξ' = |X| p' Ξ` as formal power series in the
activity, with `|X|` the volume. Together with `Ξ (0) = 1` this says `Ξ = exp (|X| p)`. -/
theorem mayer_first [IsFiniteMeasure μ] :
    PowerSeries.derivative (h.partitionSeries μ) =
      PowerSeries.C (μ.real Set.univ) * PowerSeries.derivative (h.pressureSeries μ) *
        h.partitionSeries μ := by
  sorry

/-- **Mayer's second theorem**: the virial series of the pressure, evaluated at the series of the
density, is the series of the pressure. -/
theorem mayer_second (hh : Integrable h μ) :
    h.pressureSeries μ = (h.virialSeries μ).subst (h.densitySeries μ) := by
  sorry

/-- **Convergence** for `0 ≤ z` and `e C z < 1`, with `C = ∫ |h|`: in a finite volume the logarithm
of the grand partition function is the volume times the pressure. -/
theorem log_partitionFunction [IsFiniteMeasure μ] {z : ℝ} (hz0 : 0 ≤ z)
    (hz : Real.exp 1 * h.strength μ * z < 1) :
    0 < h.partitionFunction μ z ∧
      Real.log (h.partitionFunction μ z) = μ.real Set.univ * h.pressure μ z := by
  sorry

/-- **The virial expansion with its remainder**: at small activities the pressure is the virial
polynomial of the density of any degree `m`, up to a multiple of the power `m + 1` of the density.
The range of activities does not depend on `m`. -/
theorem virial_remainder (hh : Integrable h μ) :
    ∃ r > 0, ∀ m : ℕ, ∃ K, ∀ z ∈ Set.Icc 0 r,
      |h.pressure μ z - (h.density μ z - ∑ k ∈ Icc 2 m,
        (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral μ (k - 1) * h.density μ z ^ k)| ≤
        K * h.density μ z ^ (m + 1) := by
  sorry

/-- **Convergence of the virial series**: at small activities the virial series converges absolutely
at the density, and its sum is the pressure. -/
theorem virial_convergence (hh : Integrable h μ) :
    ∃ r > 0, ∀ z ∈ Set.Icc 0 r,
      Summable (fun k ↦ |PowerSeries.coeff k (h.virialSeries μ) * h.density μ z ^ k|) ∧
      h.pressure μ z = ∑' k, PowerSeries.coeff k (h.virialSeries μ) * h.density μ z ^ k := by
  sorry

end Series

section Limit

variable {D : ℕ} {h : RepulsiveInteraction (Fin D → ℝ)} {a : ℝ}

/-- **Periodizations exist**: an interaction of range `a` on the space has a periodization on every
periodic cube of side more than `2 a`, so the hypotheses of the next two theorems can be satisfied.
-/
theorem exists_periodization (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0) :
    ∃ h' : ∀ L : ℝ, RepulsiveInteraction (Fin D → AddCircle L),
      ∀ L, 2 * a < L → IsPeriodization h (h' L) := by
  sorry

/-- **The thermodynamic limit of the grand canonical ensemble**, for an interaction of finite range
in a periodic cube of side `L`, as `L → ∞`. -/
theorem grandCanonical_limit (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0)
    (h' : ∀ L : ℝ, RepulsiveInteraction (Fin D → AddCircle L))
    (hh' : ∀ L, 2 * a < L → IsPeriodization h (h' L))
    {z : ℝ} (hz0 : 0 ≤ z) (hz : Real.exp 1 * h.strength volume * z < 1)
    {L : ℕ → ℝ} [∀ k, Fact (0 < L k)] (hL : Tendsto L atTop atTop) :
    Tendsto (fun k ↦ Real.log ((h' (L k)).partitionFunction volume z) / L k ^ D) atTop
      (𝓝 (h.pressure volume z)) := by
  sorry

/-- **The virial expansion of the equation of state.** For `N` particles in a periodic cube of
volume `N v`, the logarithm of `Z_N / N!` divided by `N` tends, for every large enough volume `v`
per particle, to a limit `F (v)` as `N → ∞`. The derivative `P` of `F` is the pressure divided by
`kT`, and `P (v) v = 1 - ∑_{k ≥ 2} (k - 1) / k! D_k v^{-(k-1)}`, where the series converges
absolutely; in the statement its index is `k - 2`. For every `m`, the sum of the terms with `k ≤ m`
gives `P (v) v` up to a multiple of `v^{-m}`. -/
theorem virial_expansion (hD : 0 < D)
    (ha : ∀ x : Fin D → ℝ, (∃ k, a ≤ |x k|) → h x = 0)
    (h' : ∀ L : ℝ, RepulsiveInteraction (Fin D → AddCircle L))
    (hh' : ∀ L, 2 * a < L → IsPeriodization h (h' L)) :
    ∃ v₀ > 0, ∃ F P : ℝ → ℝ,
      (∀ v > v₀, ∀ (L : ℕ → ℝ) [∀ N, Fact (0 < L N)], (∀ᶠ N in atTop, L N ^ D = N * v) →
        Tendsto (fun N : ℕ ↦ Real.log ((h' (L N)).configIntegral volume N / N.factorial) / N) atTop
          (𝓝 (F v))) ∧
      (∀ v > v₀, HasDerivAt F (P v) v) ∧
      (∀ v > v₀,
        Summable (fun k : ℕ ↦ |(k + 1 : ℝ) / (k + 2).factorial *
          h.irreducibleIntegral volume (k + 1) * (v⁻¹) ^ (k + 1)|) ∧
        P v * v = 1 - ∑' k : ℕ, (k + 1 : ℝ) / (k + 2).factorial *
          h.irreducibleIntegral volume (k + 1) * (v⁻¹) ^ (k + 1)) ∧
      ∀ m : ℕ, ∃ K, ∀ v > v₀, |P v * v - (1 - ∑ k ∈ Icc 2 m,
        (k - 1 : ℝ) / k.factorial * h.irreducibleIntegral volume (k - 1) * (v⁻¹) ^ (k - 1))| ≤
          K * (v⁻¹) ^ m := by
  sorry

end Limit

end MayerExpansionChallenge
