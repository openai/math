module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent.Pull
import OAI.NumberTheory.Langlands.BUP.Via

/-!
# Scaling a pooled bill across a square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent

open Filter CategoryTheory

variable {I ι : Type} {L : Lab ι} {U : UFrame I}
variable {V W : I → Venue L}
variable {x : ∀ i, (V i).C.Obj → ℂ} {y : ∀ i, (W i).C.Obj → ℂ}

variable [BookLaw] (hx : Solvent U V x) (hy : Solvent U W y)
include hx hy

lemma bill_scaled {A B : Venue L}
    {E : A.C ⟶ B.C} {F : A.C ⟶ (mix U V).C} {G : B.C ⟶ (mix U W).C}
    {H : (mix U V).C ⟶ (mix U W).C}
    {f : ∀ i, (V i).C ⟶ (W i).C}
    (v : (Catalog.family U V).bup.Via (Catalog.family U W).bup id f H)
    (sq : F ≫ H = E ≫ G) {r : ℝ} (hr : r ≠ 0)
    (h : ∀ᶠ i in U.f, (f i).pull (y i) = r • x i) :
    E.pull (bill U W G y) = r • bill U V F x := by
  have p : H.pull (pool U W y) = r • pool U V x :=
    (H.collect_eq_iff _ _ hr).mp
      (v.collect hx.valid hy.valid hx.summable hy.summable tendsto_id hr tendsto_const_nhds h)
  rw [hy.bill_comp sq.symm]
  unfold bill
  rw [hy.charge.pull_comp, p]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent
