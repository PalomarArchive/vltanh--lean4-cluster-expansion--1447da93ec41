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

/-! # Clusters of interacting particles: the definitions

**Graphs.** All graphs are graphs on one finite type `V`; a graph on a set `S` of points is a graph
on `V` whose edges join points of `S`. Each edge `e` has a weight `f e`, and the weight of a graph
is the product of the weights of its edges.

* `SimpleGraph.IsConnectedOn`, `SimpleGraph.IsTwoConnectedOn`: the graphs that are connected on `S`,
  and those that remain connected when any one point is removed.
* `SimpleGraph.connSum`, `SimpleGraph.twoConnSum`: the sums of the weights of these graphs.
* `SimpleGraph.pairProd`: the product of `1 + f e` over the pairs `e` of points of `S`.

**Interactions.** The particles are at points of a commutative group `X` with an invariant measure
`μ`, such as the space `ℝ^D` or a torus. Two particles at `x` and `y` interact through `h (x - y)`,
Mayer's function `exp (-u (x - y) / kT) - 1` of the potential `u`. For a repulsive potential,
`0 ≤ u ≤ ∞`, it has values in `[-1, 0]`; for hard bodies it is `-1` when the bodies overlap and `0`
otherwise.

* `RepulsiveInteraction X`: the function `h`, even, measurable, with values in `[-1, 0]`.
* `RepulsiveInteraction.configIntegral`: the configuration integral `Z_N`.
* `RepulsiveInteraction.clusterIntegral`, `RepulsiveInteraction.irreducibleIntegral`: the integrals
  of the sums over the connected and the two-connected graphs on `n + 1` particles, one of them at
  the origin.
* `RepulsiveInteraction.pressure`, `RepulsiveInteraction.density`,
  `RepulsiveInteraction.partitionFunction`: the functions of the activity, and their formal power
  series.
* `RepulsiveInteraction.IsPeriodization`: the interaction on a periodic cube.

This module imports only Mathlib. `scripts/sync_challenge_defs.py` copies the block between the
markers into the Challenge. -/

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
