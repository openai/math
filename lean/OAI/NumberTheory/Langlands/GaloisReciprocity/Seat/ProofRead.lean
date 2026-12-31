module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Generic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RadixOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Extend
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccExist
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Generic laws from rank interpolation
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections _root_.MeasureTheory OrderDual
open scoped Ac NNReal

variable {R : Arith} {K : Sky} {S : Seat R K}

namespace Valid

open CategoryTheory.Langlands

variable [LengthComplete R.G] (s : S.Valid) (C : R.Bundle)
variable {w v : ℝ} {F G : Profile K.G}
include s

private lemma smono (hw : 0 ≤ w) (h : F.toFun ≤ᵐ[K.κ] G) :
    S.slot C w F ≤ S.slot C w G :=
  (tRight C.gen).sub_mono ((s.phase.label.kernel_laws s.phase.tape hw).of_ae_le h)

private lemma ssup (hw : 0 ≤ w) (F G) :
    S.slot C w (F ⊔ G) = S.slot C w F ⊔ S.slot C w G := by
  rw [slot, (s.phase.label.kernel_laws s.phase.tape hw).sup,
    (tRight_exact _).sub_inf]
  rfl

private lemma rslot {q} (hq : q ∈ S.t.uses) (hv : 0 ≤ v) (h : v ≤ w) (F) :
    S.rad C q v w (S.slot C w F) = S.slot C v F := by
  rw [slot, slot, ← s.phase.label.kernel_rad_pull s.phase.tape hq hv h,
    (tRight_exact _).sub_pull]
  rfl

variable [HaveTapeRank]

private lemma size (hw : 0 ≤ w) (F) :
    rk (S.slot C w F) = min F.mass w * C.rank := by
  have h : len _ (S.t.T w).gen = S.t.mult * w := s.phase.tape.rank hw
  rw [rk_slot_kernel, rk_dual, h, s.phase.interpolates hw, s.mult,
    one_mul, one_mul]
  congr 1
  rcases le_total F.mass w with e|e
  · rw [max_eq_left (sub_nonneg.mpr e), min_eq_left e]
    abel
  rw [max_eq_right (sub_nonpos.mpr e), min_eq_right e, sub_zero]

private lemma size' (hw : F.mass ≤ w) :
    rk (S.slot C w F) = F.mass * C.rank := by
  rw [s.size C (F.mass_nonneg.trans hw), min_eq_left hw]

private lemma sinf (h : (F ⊔ G).mass ≤ w) :
    S.slot C w (F ⊓ G) = S.slot C w F ⊓ S.slot C w G := by
  have hw := Profile.mass_nonneg _ |>.trans h
  have f : (F ⊓ G).toFun ≤ᵐ[K.κ] F := Filter.Eventually.of_forall fun _ => inf_le_left
  have g : (F ⊓ G).toFun ≤ᵐ[K.κ] G := Filter.Eventually.of_forall fun _ => inf_le_right
  have f' : F.mass ≤ w := (mass_le (Filter.Eventually.of_forall fun _ => le_sup_left)).trans h
  have g' : G.mass ≤ w := (mass_le (Filter.Eventually.of_forall fun _ => le_sup_right)).trans h
  refine eq_of_le_of_rk_ge (le_inf (s.smono C hw f) (s.smono C hw g)) ?_
  rw [s.size' C ((mass_le f).trans f')]
  have e := rk_sup_add_rk_inf (S.slot C w F) (S.slot C w G)
  rw [← s.ssup C hw, s.size' C h, s.size' C f', s.size' C g', ← add_mul,
    ← Profile.mass_sup_add_mass_inf, add_mul] at e
  exact (add_left_cancel e).le

private lemma generic : S.Generic where
  usable := let ⟨q,hq,_⟩ := s.phase.tape.exists_large 0; ⟨q,hq⟩
  slot_mono C := s.smono C
  slot_bot C _ hw := by
    rw [slot, (s.phase.label.kernel_laws s.phase.tape hw).zero, AF.sub_top]
    rfl
  slot_sup C := s.ssup C
  slot_inf C := s.sinf C
  rk_slot C := s.size C
  rad_slot C := s.rslot C
  rk_rad C := by
    intro q v w F X hq hv h hx
    have g (Y Z) : gap (S.rad C q v w Y) (S.rad C q v w Z) ≤ gap Y Z := by
      rw [rad, rad, gap_toDual, ← show gap Z.ofDual Y.ofDual = gap Y Z from
        (gap_toDual Y.ofDual Z.ofDual).symm]
      exact (S.radixG C q v w).gap_pull ..
    have k := S.rad_mono C q v w hx
    have g₁ := g X ⊥
    have g₂ := g (S.slot C w F) X
    rw [rad_bot, gap, gap, inf_bot_eq, inf_bot_eq, rk_emit_bot, rk_emit_bot] at g₁
    rw [gap, gap, inf_eq_right.mpr k, inf_eq_right.mpr hx,
      s.rslot C hq (F.mass_nonneg.trans hv) h, s.size' C hv, s.size' C (hv.trans h)] at g₂
    linarith only [g₁, g₂]
  rad_onto C := by
    intro q v w F Y hq hv h hy
    rw [← s.rslot C hq (F.mass_nonneg.trans hv) h] at hy
    refine ⟨toDual ((S.radixG C q v w).push Y.ofDual) ⊓ _, inf_le_right, ?_⟩
    exact (congrArg toDual ((S.radixG C q v w).pull_sup_push _ _)).trans (inf_eq_left.mpr hy)

end Valid

namespace Generic
variable (g : S.Generic)
include g

private lemma draw_read (C F X) : S.Read C F (S.draw C F X) where
  le_slot _ := inf_le_left
  rad := by
    intro q v w hq hv h
    have hv0 := F.mass_nonneg.trans hv.le
    apply eq_of_le_of_rk_ge
    · exact le_inf (g.rad_le_slot hq hv0 h inf_le_left)
        ((S.rad_mono _ _ _ _ inf_le_right).trans (S.rad_st_le ..))
    · rw [g.rk_rad C hq hv.le h (X := S.draw C F X w) inf_le_left,
        g.rank_draw C hv0, min_eq_left hv.le,
        g.rank_draw C (hv0.trans h), min_eq_left (hv.le.trans h)]
  split := by
    intro w hw s hs
    have hw0 := F.mass_nonneg.trans hw.le
    apply (Halves.iff_rank (g.slot_mask_disjoint hw.le hs)).mpr
    rw [g.draw_inf_slot C hw0 (restrict_le ..), g.draw_inf_slot C hw0 (restrict_le ..),
      g.rank_draw C hw0, g.rank_draw C hw0, g.rank_draw C hw0,
      min_eq_left ((mass_le (restrict_le ..)).trans hw.le),
      min_eq_left ((mass_le (restrict_le ..)).trans hw.le),
      min_eq_left hw.le, rk_emit_bot, add_zero, ← add_mul,
      Profile.mass_restrict, Profile.mass_restrict,
      integral_add_compl hs F.integrable]
    rfl

omit g in
private lemma cyl_read (C N) {F x} (hx : S.Read C F x) :
    S.Read (C.tensor N) F (S.cyl C N x) where
  le_slot hw :=
    (S.cylCut_mono C N _ (hx.le_slot hw)).trans_eq (S.cylCut_slot ..)
  rad hq hv h := by rw [cyl, rad_cylCut, hx.rad hq hv h, cyl]
  split := by
    intro w hw s hs
    rw [cyl, ← S.cylCut_slot C N, ← S.cylCut_slot C N, ← cylCut_inf,
      ← cylCut_inf, ← cylCut_sup, hx.split hw s hs]

omit g in
private lemma iso_read (C D i) {F x} (hx : S.Read C F x) :
    S.Read D F (S.changeCoeff C D i x) where
  le_slot hw :=
    (S.isoCut_mono C D i _ (hx.le_slot hw)).trans_eq (S.isoCut_slot ..)
  rad hq hv h := by rw [changeCoeff, rad_isoCut, hx.rad hq hv h, changeCoeff]
  split := by
    intro w hw s hs
    rw [changeCoeff, ← S.isoCut_slot C D i, ← S.isoCut_slot C D i, ← isoCut_inf,
      ← isoCut_inf, ← isoCut_sup, hx.split hw s hs]

private lemma mkLaw (s : S.Valid) : S.ReadLaw where
  toGeneric := g
  draw := g.draw_read
  cyl C N := cyl_read C N
  changeCoeff C D i := iso_read C D i
  resize _ _ _ _ hx := (s.extension_spec g hx).1
  resize_eq _ _ _ _ hx := fun {_} => (s.extension_spec g hx).2 _
  occupation _ _ _ hx := g.has_occupation hx
  occ_draw C F X := by
    let c : ℝ≥0 := ⟨rk X, (rk_emit_bot _).symm.trans_le (rk_mono bot_le)⟩
    change (S.occ C F (S.draw C F X)).toFun =ᵐ[K.κ] (c • F : Profile K.G)
    obtain ⟨w,hw⟩ := exists_gt F.mass
    have hw0 := F.mass_nonneg.trans hw.le
    apply ae_eq_of_masks
    intro t ht
    rw [← g.has_occupation (g.draw_read ..) w hw, g.draw_inf_slot C hw0 (restrict_le ..),
      g.rank_draw C hw0, min_eq_left ((mass_le (restrict_le ..)).trans hw.le),
      restrict_smul, Profile.mass_smul]
    exact mul_comm _ _
  occ_cyl C N F x hx := by
    let c : ℝ≥0 := ⟨N.rank, R.rank_nonneg _⟩
    change (S.occ _ F (S.cyl C N x)).toFun =ᵐ[K.κ] (c • S.occ C F x : Profile K.G)
    obtain ⟨w,hw⟩ := exists_gt F.mass
    apply ae_eq_of_masks
    intro t ht
    rw [← g.has_occupation (cyl_read C N hx) w hw, cyl, ← S.cylCut_slot C N,
      ← cylCut_inf, rk_cylCut, g.has_occupation hx w hw, restrict_smul, Profile.mass_smul]
    exact mul_comm _ _
  occ_changeCoeff C D i F x hx := by
    obtain ⟨w,hw⟩ := exists_gt F.mass
    apply ae_eq_of_masks
    intro t ht
    rw [← g.has_occupation (iso_read C D i hx) w hw, changeCoeff, ← S.isoCut_slot C D i,
      ← isoCut_inf, rk_isoCut, g.has_occupation hx w hw]

end Generic

public lemma Valid.readLaw [LengthComplete R.G] [HaveTapeRank] (s : S.Valid) :
    S.ReadLaw :=
  s.generic.mkLaw s

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
