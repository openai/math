module

public import OAI.NumberTheory.Langlands.LatticeModifications.Projective
public import OAI.NumberTheory.Langlands.LatticeModifications.Reverse

/-!
# Upward modifications

Classification of upward modifications of a lattice. For an upward
step of rank `r` the point is encoded using `QuotientPoint` of rank
`n-r`, i.e. by a rank-`r` subbundle (see `subbundle_iff`).
We identify its fiber with the step quotient via `stepQuotUp`, so
on dividing by `z` it gives the line in `z⁻¹M/M` (§2.1).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}

open scoped Pointwise

lemma subbundle_iff (hm : IsLattice z n M) (hr : r ≤ n)
    (U : Submodule B (Change π M)) :
    HasRank B U r ∧ FiniteProjective B (Change π M ⧸ U) ↔
      HasRank B (Change π M ⧸ U) (n - r) :=
  (hm.hasRank.baseChange (isBC_toChange π M)).subbundle_iff hr

/-- The upward modification classified by a subbundle of `M/zM`. -/
def modifyUp (z : R) (q : QuotientPoint B (Change π M) r) : Submodule R V :=
  divide z (modify q)

lemma isModification_modifyUp (H : Leg z π) (hm : IsLattice z n M)
    (q : QuotientPoint B (Change π M) r) :
    IsModification z π (n-r) (modifyUp z q) M :=
  (isModification_modify q H).reverseDivide H hm.hasRank hm.invertible

lemma isLattice_modifyUp (H : Leg z π) (hm : IsLattice z n M)
    (q : QuotientPoint B (Change π M) r) :
    IsLattice z n (modifyUp z q) :=
  ((isModification_modify q H).isLattice H hm).divide

lemma stepKernel_modifyUp (H : Leg z π) (hm : IsLattice z n M)
    (q : QuotientPoint B (Change π M) r) :
    stepKernel π M (z • modifyUp z q) = q.kernel := by
  rw [modifyUp, smul_divide hm.invertible.2, stepKernel_modify q H]

lemma IsModification.modifyUp_reverse (h : IsModification z π r L M)
    (H : Leg z π) (hl : IsLattice z n L) :
    modifyUp z (h.reverse H hl.hasRank).point = L := by
  rw [modifyUp, (h.reverse H hl.hasRank).modify_point H, divide_smul hl.invertible.1]

/-- §2.1: classification of upward modifications as lattices. -/
def upward (H : Leg z π) (hm : IsLattice z n M) (hr : r ≤ n) :
    QuotientPoint B (Change π M) (n-r) ≃
      { L // IsLattice z n L ∧ IsModification z π r L M } where
  toFun x := ⟨modifyUp z x, isLattice_modifyUp H hm x, by
    simpa only [Nat.sub_sub_self hr] using isModification_modifyUp H hm x⟩
  invFun y := (y.2.2.reverse H y.2.1.hasRank).point
  left_inv x := QuotientPoint.ext (stepKernel_modifyUp H hm x)
  right_inv y := Subtype.ext (y.2.2.modifyUp_reverse H y.2.1)

end OAI.NumberTheory.Langlands.LatticeModifications
