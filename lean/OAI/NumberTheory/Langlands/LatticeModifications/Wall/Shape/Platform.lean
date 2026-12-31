module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Glide

/-! Platform coordinates. -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space

variable {R : Roster} (S : Shape R) (l : ℕ) [NeZero l]

def link :
    R.meadow S.Rung ×ₛ R.meadow (S.Wing l) ⟶ R.meadow (S.Full l) where
  app z := Sum.elim z.1 z.2 ∘ fullEquiv.symm
  naturality := by
    intro A B f z
    funext i
    change Sum.elim _ _ (fullEquiv.symm i) = (core.map R.p f) (Sum.elim _ _ (fullEquiv.symm i))
    cases fullEquiv.symm i <;> rfl

def unlink :
    R.meadow (S.Full l) ⟶ R.meadow S.Rung ×ₛ R.meadow (S.Wing l) :=
  prod.lift
    (Ground.meadow.reindex (fullEquiv ∘ Sum.inl))
    (Ground.meadow.reindex (fullEquiv ∘ Sum.inr))

def linked :
    R.meadow S.Rung ×ₛ R.meadow (S.Wing l) ≅ R.meadow (S.Full l) where
  hom := link S l
  inv := unlink S l
  hom_inv_id := by
    ext A z; apply Prod.ext
    · funext i
      change Sum.elim _ _ (fullEquiv.symm (fullEquiv (.inl i))) = _
      rw [Equiv.symm_apply_apply]; rfl
    · funext i
      change Sum.elim _ _ (fullEquiv.symm (fullEquiv (.inr i))) = _
      rw [Equiv.symm_apply_apply]; rfl
  inv_hom_id := by
    ext A z
    funext i
    obtain ⟨i,rfl⟩ := fullEquiv.surjective i
    change Sum.elim _ _ (fullEquiv.symm (fullEquiv i)) = _
    rw [Equiv.symm_apply_apply]
    cases i <;> rfl

def pins : S.Platform l ⟶ R.meadow (S.Full l) :=
  prod.map (𝟙 _) (S.loftIncl l) ≫ (S.linked l).hom

variable {S l} {A : R.Alg}

lemma all_pins (z : S.Platform l A) (p : R.Coord A → Prop) :
    (∀ i, p ((S.pins l).app z i)) ↔ (∀ i, p (z.1 i)) ∧ ∀ d, p (z.2.1 d) := by
  change (∀ i, p (Sum.elim _ _ (fullEquiv.symm i))) ↔ _
  rw [fullEquiv.surjective.forall]
  simp only [Equiv.symm_apply_apply, Sum.forall]
  rfl

lemma pins_zero :
    (S.pins l).app (A := A) Platform.zero = fun _ => 0 :=
  funext ((all_pins _ (· = 0)).mpr ⟨fun _ => rfl, fun _ => rfl⟩)

def spanGlide (k : ℕ) (x : S.FullMat (baseAlg R.k)) :
    S.Platform l ⟶ R.meadow (S.Full l) :=
  glide l k x l ≫ reeds (jet l x)

lemma spanGlide_zero (k : ℕ) (x : S.FullMat (baseAlg R.k)) :
    (spanGlide (l := l) k x).app (A := baseAlg R.k) Platform.zero = fun _ => 0 := by
  rw [spanGlide, Space.comp_app, glide_zero, reeds_center]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
