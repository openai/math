module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Linear ordering of loop factors

*Arithmetic estimates* H and K. Building on Tune (before ABI change) and mathlib. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

/-- Enumeration (of a finite type). In Tune used for ordering product factors,
so the head is leftmost and is traversed *last* (then reverse for inverse). -/
structure FullOrder (I : Type*) where
  order : List I
  nodup : order.Nodup
  full : ∀ i : I, i ∈ order

namespace FullOrder
variable {I : Type*}

def std (I : Type*) [Fintype I] : FullOrder I where
  order := Finset.univ.toList
  nodup := Finset.nodup_toList _
  full _ := by simp

/-- Grouped, a block at a time. -/
def sigma (p : FullOrder I) {J : I → Type*} (q : ∀ i, FullOrder (J i)) :
    FullOrder (Sigma J) where
  order := p.order.sigma (fun i => (q i).order)
  nodup := p.nodup.sigma fun i => (q i).nodup
  full := by
    rintro ⟨i,j⟩
    exact List.mem_sigma.mpr ⟨p.full i,(q i).full j⟩

lemma sum (p : FullOrder I) [Fintype I] {A : Type*} [AddCommMonoid A] (w : I → A) :
    (p.order.map w).sum = ∑ i, w i := by
  have ep := (List.perm_ext_iff_of_nodup p.nodup (std I).nodup).mpr
    (fun i => iff_of_true (p.full i) ((std I).full i))
  exact (ep.map w).sum_eq.trans (Finset.sum_map_toList _ _)

end FullOrder
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
