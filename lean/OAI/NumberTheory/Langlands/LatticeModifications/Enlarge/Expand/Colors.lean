module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Tandem
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Scale
public import OAI.NumberTheory.Langlands.Slots
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.Slots.SlotsPack

/-!
# Battery options for an enlargement

Users can add a new store of all battery colors. Thus matching
with arbitrary length-one batteries gives the matching hypothesis
for the skeleton result (`Hoist.basis`), by cofinality. We use
the right-battery convention in this criterion and the left-battery
convention internally in storage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand

open scoped Ac

variable {M L : Ac.{0}} [Tensor L] {S T : Store} {B : ChartBook S} {D : ChartBook T}
  {J : PackOn D L} {X Y : L}

section Cover

variable {i : D.Chart} {Z : L}

private def reorder {X Y W Z : L} (e : IsoA X (Y ⊗ₒ Z)) :
    IsoA (X ⊗ₒ W) (Y ⊗ₒ W ⊗ₒ Z) :=
  (e.tensor (.refl W)).trans ((tAssoc ..).trans ((IsoA.refl _).tensor (tBraid ..)))

private theorem reorder_nat {W : L} (e : IsoA (J.bat i) (W ⊗ₒ Z)) (f : Mor X Y) :
    (reorder e).inv ≫ₐ _ ◁ₐ f = W ◁ₐ (f ▷ₐ Z) ≫ₐ (reorder e).inv := by
  unfold reorder
  strings

theorem match_cover (c : J.Covers i Z) (h : Nonempty (IsoA (X ⊗ₒ Z) (Y ⊗ₒ Z))) :
    Nonempty (IsoA (J.bat i ⊗ₒ X) (J.bat i ⊗ₒ Y)) := by
  obtain ⟨W, ⟨e⟩⟩ := c
  obtain ⟨g⟩ := h
  exact ⟨(reorder e).trans (((IsoA.refl W).tensor g).trans (reorder e).symm)⟩

theorem split_cover (c : J.Covers i Z) {f : Mor X Y} (h : (f ▷ₐ Z).SplitEpi) :
    (J.bat i ◁ₐ f).SplitEpi := by
  obtain ⟨W, ⟨e⟩⟩ := c
  obtain ⟨s, hs⟩ := h
  refine ⟨(reorder e).hom ≫ₐ W ◁ₐ s ≫ₐ (reorder e).inv, ?_⟩
  rw [Mor.seq_assoc, Mor.seq_assoc, reorder_nat, ← Mor.seq_assoc (W ◁ₐ s),
    ← wl_seq, hs, tMap_aid, Mor.aid_seq, IsoA.hom_inv]

end Cover

variable [Abel L] [Measured L]

theorem matches_cofinal (c : J.Cofinal (len L))
    (h : ∀ X Y, len L X = len L Y →
      ∃ Z, len L Z = 1 ∧ Nonempty (IsoA (X ⊗ₒ Z) (Y ⊗ₒ Z))) :
    Matches J := by
  intro X Y r
  obtain ⟨Z, z, e⟩ := h X Y r
  obtain ⟨i, a⟩ := c Z z
  exact ⟨i, match_cover a e⟩

theorem splits_cofinal (c : J.Cofinal (len L))
    (h : ∀ ⦃X Y⦄ (f : Mor X Y), f.Epic →
      ∃ Z, len L Z = 1 ∧ (f ▷ₐ Z).SplitEpi) :
    Splits J := by
  intro X Y f r
  obtain ⟨Z, z, s⟩ := h f r
  obtain ⟨i, a⟩ := c Z z
  exact ⟨i, split_cover a s⟩

variable [Tensor M] {K : PackOn B M}

namespace Tandem

theorem rich (K : PackOn B M) (F : TFun M L) (h : J.Rich (len L)) :
    (pack K F J).Rich (len L) := by
  intro X hx
  obtain ⟨i, ⟨e⟩⟩ := h X hx
  exact ⟨(B.empty, i), ⟨(tLUnit X).symm.trans ((K.after F).unit.tensor e)⟩⟩

theorem small [TensorMeasured L] {F : TFun M L}
    (h : (K.after F).Small (len L)) (k : J.Small (len L)) :
    (pack K F J).Small (len L) := by
  rintro ⟨i, j⟩
  change len L ((K.after F).bat i ⊗ₒ J.bat j) = 1
  rw [len_tObj, h, k, one_mul]

end Tandem

variable [TensorMeasured L]

theorem fresh_pack (L : Ac.{0}) [Tensor L] [Abel L] [Measured L] [TensorMeasured L] :
    ∃ J : PackOn (Slots.book {X // len L X = 1}) L,
      (∀ x, Nonempty (IsoA (J.bat (Slots.single x)) x.1.1)) ∧
      J.Small (len L) ∧ J.Rich (len L) := by
  have := Slots.kit.{0,0}
  obtain ⟨J, r⟩ := Slots.Kit.exists_pack (Subtype.val (p := fun X => len L X = 1))
  refine ⟨J, r, Slots.small J (len L).iso len_tObj (len_tUnit L) (fun x => ?_), fun X hx => ?_⟩
  · obtain ⟨e⟩ := r x
    exact ((len L).iso e).trans x.1.property
  · obtain ⟨e⟩ := r (⟨X, hx⟩, 0)
    exact ⟨_, ⟨e.symm⟩⟩

variable [Abel M] [Measured M] [TensorMeasured M]

theorem Amplified.small_after (U : Amplified K) [U.w.Sound]
    (F : TFun M L) (h : F.toAF.Faithful) :
    (K.after F).Small (len L) :=
  fun i => ((U.scales_of_faithful F h).len_eq _).trans (U.small i)

theorem Amplified.allLengths_after (U : Amplified K) [U.w.Sound]
    (F : TFun M L) (h : F.toAF.Faithful) :
    AllLengths L where
  exists_len r hr := by
    obtain ⟨X, hx⟩ := U.allLengths.exists_len r hr
    exact ⟨_, ((U.scales_of_faithful F h).len_eq X).trans hx⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
