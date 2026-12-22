module

public import ClusterExpansion.Graph.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Repulsive interactions and their cluster integrals

The particles are at points of a commutative group `X` with an invariant measure `μ`, such as the space
`ℝ^D` or a torus. Two particles at `x` and `y` interact through a function `h (x - y)`, Mayer's function
`exp (-u (x - y) / kT) - 1` of the potential `u`. For a repulsive potential, `0 ≤ u ≤ ∞`, it has its
values in `[-1, 0]`; for hard bodies it is `-1` when the bodies overlap and `0` otherwise.

## Main definitions

* `RepulsiveInteraction X`: the function `h`, even, measurable, with values in `[-1, 0]`.
* `RepulsiveInteraction.configIntegral`: the integral of `∏_{i<j} (1 + h (x i - x j))` over the
  positions of `N` particles.
* `RepulsiveInteraction.clusterIntegral`, `RepulsiveInteraction.irreducibleIntegral`: the integrals of
  the sums over the connected and the two-connected graphs on `n + 1` particles, one of them fixed at the
  origin.
-/

@[expose] public section

open Finset MeasureTheory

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

@[fun_prop] theorem measurable : Measurable h := h.measurable'

theorem neg_one_le (x : X) : -1 ≤ h x := h.neg_one_le' x

theorem nonpos (x : X) : h x ≤ 0 := h.nonpos' x

/-- The weight `h (x i - x j)` of the edge between the particles `i` and `j`. -/
def edge {V : Type*} (x : V → X) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ h (x i - x j), fun i j ↦ by
    beta_reduce; rw [← h.map_neg, neg_sub]⟩

@[simp] theorem edge_mk {V : Type*} (x : V → X) (i j : V) : h.edge x s(i, j) = h (x i - x j) := rfl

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

/-- The integral of the sum over the two-connected graphs on `n + 1` particles, the first of them at the
origin: `n!` times Mayer's irreducible integral `β_n`. -/
noncomputable def irreducibleIntegral (n : ℕ) : ℝ :=
  ∫ y : Fin n → X, SimpleGraph.twoConnSum (h.edge (Fin.cons 0 y : Fin (n + 1) → X)) univ
    ∂Measure.pi fun _ ↦ μ

/-- The integral of `|h|`: for hard bodies, the volume that a body excludes for the centre of
another. -/
noncomputable def strength : ℝ := ∫ x, |h x| ∂μ

end RepulsiveInteraction
