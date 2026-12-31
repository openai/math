module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.TightLink
public import OAI.NumberTheory.Langlands.AcBasic

import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange

/-! Images of whole-wire relations, with tensor and specialization. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slot

open scoped Ac

variable {C : Ac} {X Y : C}

section
variable {S : PP C} {R : S.pred (bip X Y)}

lemma image_mono (S : PP C) (R : S.pred (bip X Y)) : Monotone (S.image R) :=
  fun _ _ h => S.map_mono _ (inf_le_inf le_rfl (S.pre_mono _ h))

lemma image_sup (h : S.dom R = ⊤) (p q) :
    S.image R (p ⊔ q) = S.image R p ⊔ S.image R q := by
  apply le_antisymm _ (sup_le (image_mono S R le_sup_left) (image_mono S R le_sup_right))
  simp only [pp_chase]
  rintro y ⟨_,⟨x,x',hx,hx',rfl⟩,hy⟩
  obtain ⟨z,hz⟩ := total h x
  refine ⟨z,y-z,⟨x,hx,hz⟩,⟨x',hx',?_⟩,by abel⟩
  have m := S.model.sub_mem hy hz
  simpa [S.model.pair_sub_pair] using m

end

section
variable {S : RankPP C} {R : S.pred (bip X Y)}

lemma rk_piece (h : IsArrow S.toRawPP R) (p) :
    rk (R ⊓ S.pre bip.fst p) = rk p := by
  have e : S.map bip.fst R = ⊤ := h.1
  have l := S.len.exchange bip.fst R p
  rw [e,top_sup_eq,arrow_len h,add_comm] at l
  exact add_left_cancel l

lemma image_rk (h : IsArrow S.toRawPP R) (p) :
    rk p ≤ rk (S.ker R) + rk (S.image R p) := by
  let F := R ⊓ S.pre bip.fst p
  have le : F ≤ R := inf_le_left
  rw [← rk_piece h]
  simp only [RankPP.rk_eq]
  rw [← S.len.ker_add_ran F]
  exact add_le_add (rk_mono (S.pre_mono _ le)) le_rfl

lemma sp_image {P : RankPP C} (σ : Obs S P)
    (h : IsArrow S.toRawPP R) (h' : IsArrow P.toRawPP (σ.sp R)) (p) :
    P.image (σ.sp R) (σ.sp p) ≤ σ.sp (S.image R p) := by
  have e : σ.sp (R ⊓ S.pre bip.fst p) = σ.sp R ⊓ P.pre bip.fst (σ.sp p) := by
    apply eq_of_le_of_rk_ge
    · exact (σ.sp_inf_le ..).trans (inf_le_inf le_rfl (σ.sp_pre_le ..))
    · rw [rk_piece h']
      simp only [RankPP.rk_eq,σ.len]
      exact (congrArg _ (rk_piece h p)).ge
  rw [RawPP.image, ← e]
  exact σ.le_sp_map ..

end

variable [Tensor C] {S : PP C} (T : TensorPP S.toRawPP) (E : C)

/-- Another notation for relL and Sample.left, with biproduct iso explicit. -/
def flank (R : S.pred (bip X Y)) : S.pred (bip (E ⊗ₒ X) (E ⊗ₒ Y)) :=
  S.map ((tLeft E).bipIso _ _).hom (T.lcyl E R)

lemma ker_flank (R : S.pred (bip X Y)) :
    S.ker (flank T E R) = T.lcyl E (S.ker R) := by
  rw [RawPP.ker,flank,S.map_hom,← S.pre_seq,AF.bipIso_inl_inv (tLeft E) X Y]
  exact (T.lcyl_pre E bip.inl R).symm

lemma arrow_flank {R : S.pred (bip X Y)} (h : IsArrow S.toRawPP R) :
    IsArrow S.toRawPP (flank T E R) := by
  constructor
  · rw [RawPP.dom,flank,← S.map_seq,AF.bipIso_hom_fst]
    exact (T.lcyl_map E bip.fst _).symm.trans
      ((congrArg (T.lcyl E) h.1).trans (T.lcyl_top E))
  · rw [RawPP.mulVal,flank,S.map_hom,← S.pre_seq,AF.bipIso_inr_inv (tLeft E) X Y]
    exact (T.lcyl_pre E bip.inr _).symm.trans
      ((congrArg (T.lcyl E) h.2).trans (T.lcyl_bot E))

lemma image_flank (R : S.pred (bip X Y)) (p) :
    S.image (flank T E R) (T.lcyl E p) = T.lcyl E (S.image R p) := by
  rw [RawPP.image,flank,← S.map_inf_pre,← S.pre_seq,← S.map_seq,
    AF.bipIso_hom_fst,AF.bipIso_hom_snd,
    RawPP.image,T.lcyl_map,T.lcyl_inf,T.lcyl_pre]
  rfl

lemma flank_le {R G : S.pred (bip X Y)} {d}
    (h : R ≤ G ⊔ S.map bip.inr d) :
    flank T E R ≤ flank T E G ⊔ S.map bip.inr (T.lcyl E d) := by
  unfold flank
  refine (S.map_mono _ (T.lcyl_mono _ h)).trans ?_
  rw [T.lcyl_sup,T.lcyl_map,S.map_sup,← S.map_seq,
    show E ◁ₐ (bip.inr : Mor Y (bip X Y)) = (tLeft E).map bip.inr from rfl,
    AF.bipIso_inr_hom]

end OAI.NumberTheory.Langlands.FundamentalCurve.Slot
