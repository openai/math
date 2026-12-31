module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.TightLink
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Relaying across two splittings

`relay α β L Q J`: map by α, project onto L along Q, then
go backwards by β modulo J.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slot

open scoped Ac

variable {C : Ac} {X Y Z : C}

structure Split (S : RawPP C) (β : Mor Y Z) (J : S.pred Z) : Prop where
  ker : S.pre β J = ⊥
  fills : J ⊔ S.map β ⊤ = ⊤

section
variable (S : RawPP C) (α : Mor X Z) (β : Mor Y Z) (L Q J : S.pred Z)

/-- Relation including intermediate value. -/
def joint : S.pred (bip X (bip Y Z)) :=
  let z : Mor (bip X (bip Y Z)) Z := bip.snd ≫ₐ bip.snd
  S.pre z L ⊓
    S.pre ((bip.fst ≫ₐ α) - z) Q ⊓
    S.pre (z - (bip.snd ≫ₐ bip.fst ≫ₐ β)) J

def relay : S.pred (bip X Y) :=
  S.map (bip.map (aid _) bip.fst) (joint S α β L Q J)

lemma relay_hom {P : RawPP C} (h : S.Hom P) :
    h (relay S α β L Q J) = relay P α β (h L) (h Q) (h J) := by
  simp [relay, joint]
end

section
variable (S : PP C) (α : Mor X Z) (β : Mor Y Z) (L Q J : S.pred Z)

local notation "M" => S.model

lemma pair_joint (x y z) :
    (M).mem (joint S.toRawPP α β L Q J) ((M).pair x ((M).pair y z)) ↔
      (M).mem L z ∧ (M).mem Q ((M).act α x - z) ∧ (M).mem J (z - (M).act β y) := by
  simp only [joint, pp_chase, and_assoc]

lemma pair_relay (x y) :
    (M).mem (relay S.toRawPP α β L Q J) ((M).pair x y) ↔
      ∃ z, (M).mem L z ∧ (M).mem Q ((M).act α x - z) ∧ (M).mem J (z - (M).act β y) := by
  simp only [relay, pp_chase, pair_joint]
  constructor
  · rintro ⟨_,_,z,h,rfl,rfl⟩; exact ⟨z,h⟩
  · rintro ⟨z,h⟩; exact ⟨x,y,z,h,rfl,rfl⟩

variable {β L Q J}

lemma joint_arrow (hc : IsCompl L Q) (hs : Split S.toRawPP β J) :
    IsArrow S.toRawPP (joint S.toRawPP α β L Q J) := by
  constructor
  · apply top_unique
    simp only [pp_chase, pair_joint]
    intro x _
    have h : (M).mem (L ⊔ Q) ((M).act α x) := by simp [hc.sup_eq_top]
    simp only [pp_chase] at h
    obtain ⟨z,q,hz,hq,hx⟩ := h
    have h : (M).mem (J ⊔ S.map β ⊤) z := by simp [hs.fills]
    simp only [pp_chase] at h
    obtain ⟨j,_,hj,⟨y,_,rfl⟩,hy⟩ := h
    exact ⟨y,z,hz, by simpa [← hx], by simpa [← hy]⟩
  · apply bot_unique
    simp only [pp_chase, pair_joint]
    rintro y z ⟨hl,hq,hj⟩
    have hz : (M).mem (L ⊓ Q) z :=
      ((M).mem_inf ..).mpr ⟨hl, by simpa using (M).neg_mem hq⟩
    rw [hc.inf_eq_bot, (M).mem_bot] at hz
    subst z
    have hy : (M).mem (S.pre β J) y :=
      ((M).mem_pre ..).mpr (by simpa using (M).neg_mem hj)
    rw [hs.ker, (M).mem_bot] at hy
    exact ⟨hy,rfl⟩

lemma relay_arrow (hc : IsCompl L Q) (hs : Split S.toRawPP β J) :
    IsArrow S.toRawPP (relay S.toRawPP α β L Q J) := by
  obtain ⟨hd,hz⟩ := joint_arrow S α hc hs
  constructor
  · apply top_unique
    simp only [pp_chase, pair_joint, pair_relay] at hd ⊢
    exact fun x => (hd x).mpr
  · apply bot_unique
    simp only [pp_chase, pair_joint, pair_relay] at hz ⊢
    rintro y ⟨z,h⟩
    exact ((hz y z).mp h).1

variable {α}

lemma relay_link (hc : IsCompl L Q) (hs : Split S.toRawPP β J)
    (hl : S.map α ⊤ ≤ L) :
    relay S.toRawPP α β L Q J = link S.toRawPP α β J := by
  symm
  apply arrow_eq (arrow_link _ _ hs.fills hs.ker) (relay_arrow S α hc hs)
  simp only [pp_chase, pair_link, pair_relay]
  intro x y h
  exact ⟨(M).act α x, (M).mono hl ((M).map_mem _ ((M).mem_top _)), by simp,h⟩

lemma relay_image (A : S.pred X) :
    S.image (relay S.toRawPP α β L Q J) A ≤ S.pre β (J ⊔ ((S.map α A ⊔ Q) ⊓ L)) := by
  simp only [pp_chase, pair_relay]
  rintro y ⟨x,hx,z,hl,hq,hj⟩
  exact ⟨_,z, (M).neg_mem hj,
    ⟨⟨(M).act α x, _, ⟨x,hx,rfl⟩, (M).neg_mem hq, by abel⟩,hl⟩, by abel⟩

lemma relay_move {X' Y' Z' : C} {α' : Mor X' Z'} {β' : Mor Y' Z'}
    {L' Q' J' : S.pred Z'}
    (u : Mor X X') (v : Mor Y Y') (w : Mor Z Z')
    (ha : α ≫ₐ w = u ≫ₐ α') (hb : β ≫ₐ w = v ≫ₐ β')
    (hl : S.map w L ≤ L') (hq : S.map w Q ≤ Q') (hj : S.map w J ≤ J') :
    relay S.toRawPP α β L Q J ≤ S.pre (bip.map u v) (relay S.toRawPP α' β' L' Q' J') := by
  simp only [pp_chase, pair_relay]
  rintro x y ⟨z,l,q,j⟩
  have q' := (M).mono hq ((M).map_mem w q)
  have j' := (M).mono hj ((M).map_mem w j)
  rw [map_sub, ← (M).act_seq, ha, (M).act_seq] at q'
  rw [map_sub, ← (M).act_seq, hb, (M).act_seq] at j'
  exact ⟨_, (M).mono hl ((M).map_mem w l), q', j'⟩
end

lemma relay_obs {S P : RankPP C} (σ : Obs S P)
    (α : Mor X Z) {β : Mor Y Z} {L Q J : S.pred Z}
    (hc : IsCompl L Q) (hs : Split S.toRawPP β J)
    (hc' : IsCompl (σ.sp L) (σ.sp Q)) (hs' : Split P.toRawPP β (σ.sp J)) :
    σ.sp (relay S.toRawPP α β L Q J) =
      relay P.toRawPP α β (σ.sp L) (σ.sp Q) (σ.sp J) := by
  have h : σ.sp (joint S.toRawPP α β L Q J) =
      joint P.toRawPP α β (σ.sp L) (σ.sp Q) (σ.sp J) :=
    arrow_obs σ (joint_arrow _ _ hc hs) (joint_arrow _ _ hc' hs')
      ((σ.sp_inf_le ..).trans (inf_le_inf
        ((σ.sp_inf_le ..).trans (inf_le_inf (σ.sp_pre_le ..) (σ.sp_pre_le ..)))
        (σ.sp_pre_le ..)))
  have hle : relay P.toRawPP α β (σ.sp L) (σ.sp Q) (σ.sp J) ≤
      σ.sp (relay S.toRawPP α β L Q J) := by
    rw [relay, ← h]
    exact σ.le_sp_map ..
  by_contra he
  have lt := P.strict (hle.lt_of_ne (Ne.symm he))
  rw [σ.len, arrow_len (relay_arrow _ _ hc' hs'), arrow_len (relay_arrow _ _ hc hs),
    ← σ.len, σ.sp_top] at lt
  exact lt_irrefl _ lt

end OAI.NumberTheory.Langlands.FundamentalCurve.Slot
