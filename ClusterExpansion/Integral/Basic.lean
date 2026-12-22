module

public import ClusterExpansion.Graph.Basic

/-! # Repulsive interactions

The properties of Mayer's function of a repulsive interaction. -/

@[expose] public section

namespace RepulsiveInteraction

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] (h : RepulsiveInteraction X)

@[fun_prop] theorem measurable : Measurable h := h.measurable'

theorem neg_one_le (x : X) : -1 ≤ h x := h.neg_one_le' x

theorem nonpos (x : X) : h x ≤ 0 := h.nonpos' x

@[simp] theorem edge_mk {V : Type*} (x : V → X) (i j : V) : h.edge x s(i, j) = h (x i - x j) := rfl

end RepulsiveInteraction
