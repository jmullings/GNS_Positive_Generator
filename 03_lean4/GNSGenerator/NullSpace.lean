-- GNSGenerator/NullSpace.lean
module

public import GNSGenerator.CauchySchwarz

/-!
# Gate 3.5-A (part 2): the null space `N_q`

`GNS.nullSubspace`.
-/

namespace GNS

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

@[expose] public section

/-- **Theorem 3.5-A(3):** The null space `N_q = {v ∈ V : q(v,v) = 0}` is a `ℂ`-subspace. -/
def nullSubspace (q : PSDHermitianForm V) : Submodule ℂ V where
  carrier := {v | q v v = 0}
  zero_mem' := by
    change q 0 0 = 0
    exact q.map_zero_left 0
  add_mem' := by
    intro u v hu hv
    change q u u = 0 at hu
    change q v v = 0 at hv
    change q (u + v) (u + v) = 0
    rw [gns_null_iff_orthogonal] at hu hv ⊢
    intro w
    rw [q.map_add_left, hu w, hv w, add_zero]
  smul_mem' := by
    intro c v hv
    change q v v = 0 at hv
    change q (c • v) (c • v) = 0
    rw [gns_null_iff_orthogonal] at hv ⊢
    intro w
    rw [q.map_smul_left, hv w, mul_zero]

end

end GNS
