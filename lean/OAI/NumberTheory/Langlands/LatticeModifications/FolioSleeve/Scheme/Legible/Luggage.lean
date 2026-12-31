module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Lead
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Balloon

/-!
# Sailing under a marker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme.Legible

open Finset Vacuum

variable {S : Scheme} {d : Draft} {T : Tray} {X A : Tokens}
  {s : ℕ} {F : Face} {t : Token} {R : ℝ}

variable (p : S.Legible d T) (b : Balloon T F s t R X) (a : Stow T s t X A)
include p b a

lemma below : Below T t.pay (S.base d A) := by
  refine ⟨p.base a.valid,?_,?_⟩
  · intro _ m
    obtain ⟨_,h,k⟩ := mem_biUnion.mp m
    exact (p.slot (a.valid h) (Stroke.paid_sub k)).trans ((a.slot _ h).trans b.hit.slot.symm)
  · intro _ m
    obtain ⟨_,h,k⟩ := mem_biUnion.mp m
    obtain ⟨_,_,_,_,rfl⟩ := Stroke.paid_core k
    exact Tray.lags_core (a.lag _ h)

lemma hit : Hit T F s t.pay (S.base d (X ∪ A)) := by
  rw [base_union,S.base_plain d b.plain]
  exact b.hit.add (p.below b a)

lemma appends (f : F ⊆ S.shape) :
    (T.shelf F).Appends (S.tint s) (S.cell d A) X.pay where
  disj := by rw [← S.base_plain d b.plain]; exact S.base_disjoint d a.disj
  grains _ m := by rw [← S.base_plain d b.plain]; exact clean m
  lags := b.hit.lags (p.below b a)
  face _ m :=
    Face.mem_onSlots.mpr ⟨f (b.face m), by
      rw [← b.hit.slots,← slots_face]
      exact mem_image_of_mem _ m⟩

end Scheme.Legible
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
