module

public import OAI.NumberTheory.Langlands.CForm.ChipRay
import OAI.CategoryTheory.Langlands.SaturatedDown

/-!
# Recognition of cut rays by reductions

The unit-bright directions in Tits will yield a compatible family
of window cuts. This file shows that such a path comes from exactly
one generic cut; comparison is equivalent to comparison of cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac
universe u

namespace BL

variable {C : Ac} [Abel C] [Tau C] {A : FB C} {d e : ℝ}

theorem ofSb_pull_down (h : d ≤ e) (S : Sb (win d A)) :
    ofSb ((down A h).pull S) = ofSb S := by
  ext x
  rw [mem_ofSb, mem_ofSb]
  exact and_congr_right fun hx => by rw [Mor.mem_pull, down_residue h hx]

theorem ofSb_push_down (hd : 0 ≤ d) (h : d ≤ e) (S : Sb (win e A)) :
    ofSb ((down A h).push S) = ofSb S ⊔ (base A).move (-d) := by
  have eqn (T : Sb (win d A)) :
      ofSb ((down A h).push S) ≤ ofSb T ↔ ofSb S ≤ ofSb T := by
    nth_rw 2 [← ofSb_pull_down h T]
    erw [ofSb,ofSb,Layer.lift_le_lift,ofSb,ofSb,Layer.lift_le_lift]
    exact Mor.push_le_iff
  refine le_antisymm ?_ (sup_le ((eqn _).mp le_rfl) (le_ofSb hd _))
  have g := ((baseLayer A d).intervalIso (BL.floor_le _ hd)).surjective
  obtain ⟨T,k⟩ := g ⟨_, le_sup_right, sup_le (ofSb_le S) (BL.floor_le _ hd)⟩
  have r : ofSb T = ofSb S ⊔ (base A).move (-d) := congrArg Subtype.val k
  erw [← r,eqn,r]
  exact le_sup_left

private theorem lit_witness (hd : 0 ≤ d) (W : BL A) (hx : (base A).move (-d) ≤ W)
    (k : W ≤ base A) : ∃ S : Sb (win d A), ofSb S = W := by
  obtain ⟨S,h⟩ := ((baseLayer A d).intervalIso (floor_le _ hd)).surjective ⟨W,hx,k⟩
  have g : (baseLayer A d).lift S = W := congrArg Subtype.val h
  exact ⟨S,g⟩

end BL

variable [GenericSeed.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C} {A : FB C}

namespace CForm
open EBT

theorem chip_functorial {x : CForm P} {y : CForm Q} {f : Mor P Q}
    {S : Sb P} {T : Sb Q} (hf : Integral x y f) (h : f.push S ≤ T) (d : ℝ) :
    Integral (chip x S d) (chip y T d) f := by
  rw [chip,integral_from_push]
  refine ⟨?_,hf.mono le_rfl (le_chip ..)⟩
  have r : (S.incl ≫ₐ f).range ≤ T.incl.range := by simpa [Mor.range_seq]
  let g := T.incl_monic.lift _ r
  have e : g ≫ₐ T.incl = S.incl ≫ₐ f := T.incl_monic.lift_seq ..
  rw [← e,← integral_restrict (hi := T.incl_monic)]
  refine Integral.mono ?_ le_rfl ((chip_le ..).mp le_rfl).2
  rw [restrict_eshift, integral_eshift, integral_restrict, e]
  exact (integral_restrict_self ..).seq hf

theorem chip_reframe (x : CForm P) (e : IsoA P Q) (S : Sb P) (d : ℝ) :
    reframe e (chip x S d) = chip (reframe e x) (e.sub S) d := by
  rw [reframe_eq]
  exact ⟨chip_functorial (integral_reframe ..) le_rfl _,
    chip_functorial (integral_reframe_inv ..) (by change e.inv.push (e.hom.push S) ≤ _; rw [← Mor.seq_push]; simp) _⟩

end CForm

namespace LForm
open BL

variable {L : LForm P} (a : L.Chart A)

/-- Put a subobject of a window at ceiling zero. -/
def Chart.lit {d : ℝ} (S : Sb (win d A)) : L.Cell := a.embed (ofSb S)

namespace Chart

open Geometry.Langlands

variable {d e : ℝ}

theorem lit_le {S T : Sb (win d A)} : a.lit S ≤ a.lit T ↔ S ≤ T :=
  (a.embed_le).trans ((baseLayer A d).lift_le_lift)

theorem lit_push_down (hd : 0 ≤ d) (h : d ≤ e) (S : Sb (win e A)) :
    a.lit ((down A h).push S) = a.lit S ⊔ BT.shift 0 (-d) := by
  rw [lit,ofSb_push_down hd,embed_sup]
  rw [← embed_base a, ← embed_shift]
  rfl

theorem rk_lit (hd : 0 ≤ d) (S : Sb (win d A)) :
    rk (a.lit S) = rk (BT.shift (0 : L.Cell) (-d)) + rk S := by
  rw [← embed_base a,← embed_shift,lit,rk_embed,rk_embed]
  exact (baseLayer A d).rk_intervalIso (BL.floor_le _ hd) S

theorem exists_lit (hd : 0 ≤ d) {x : L.Cell} (hx : BT.shift 0 (-d) ≤ x) (k : x ≤ 0) :
    ∃ S : Sb (win d A), a.lit S = x := by
  obtain ⟨W,rfl⟩ := a.exists_embed x
    ⟨d,hx,k.trans (by simpa using BT.shift_mono (le_refl (0 : L.Cell)) hd)⟩
  rw [← a.embed_base, ← a.embed_shift, embed_le] at hx
  rw [← a.embed_base,embed_le] at k
  have l : (BL.base A).move (-d) ≤ W := hx
  obtain ⟨S,h⟩ := BL.lit_witness hd W l k
  exact ⟨S,congrArg a.embed h⟩

open CForm

theorem lit_genRed (hd : 0 ≤ d) (U : Sb (gen C A)) :
    a.lit (genRed d U) = BT.shift (chipPath (a.iso.sub U) (0 : L.Cell) d) (-d) := by
  suffices BT.shift (a.lit (genRed d U)) d = chipPath (a.iso.sub U) (0 : L.Cell) d by
    rw [← this]; simp
  apply EBT.Cell.ext
  rw [lit, ← embed_shift,val_embed,put]
  have h := a.put_base
  rw [put,toForm_base] at h
  rw [← CForm.reframe_mk]
  change CForm.reframe _ (Finish.mk (((ofSb (genRed d U)).move d).toForm)) = _
  rw [← chip_base _ hd, chip_reframe,CForm.reframe_mk,h]
  rfl

end Chart

open CForm

theorem chipPath_le_iff (U V : Sb P) (L : LForm P) :
    (∀ d, 0 ≤ d → chipPath U (0 : L.Cell) d ≤ chipPath V (0 : L.Cell) d) ↔ U ≤ V := by
  refine ⟨?_,fun h d _ => chip_mono _ _ le_rfl h le_rfl⟩
  let a := L.chart
  obtain ⟨U,rfl⟩ := a.iso.sub.surjective U
  obtain ⟨V,rfl⟩ := a.iso.sub.surjective V
  intro h
  apply a.iso.sub.monotone
  rw [← genRed_le_iff]
  intro d
  rcases le_total d 0 with hd|hd
  · exact (sb_win_nonpos hd _ _).le
  rw [← a.lit_le, a.lit_genRed hd,a.lit_genRed hd]
  exact BT.shift_mono (h _ hd) le_rfl

end LForm

open CForm

theorem flare_path {L : LForm P} (x : ℝ → L.Cell) (r : ℝ)
    (hx : ∀ d, 0 ≤ d → 0 ≤ x d ∧ x d ≤ shift 0 d ∧ rk (x d) = d * r)
    (k : ∀ d e, 0 ≤ d → d ≤ e → x d = shift (x e) (d-e) ⊔ 0) :
    ∃ U : Sb P, ∀ d, 0 ≤ d → chipPath U (0 : L.Cell) d = x d := by
  let a := L.chart
  have hc (d : ℝ) : ∃ S : Sb (win d L.model),
      rk S = max d 0 * r ∧ (0 ≤ d → a.lit S = shift (x d) (-d)) := by
    rcases lt_or_ge d 0 with hd|hd
    · exact ⟨⊥,by simp [max_eq_right hd.le], fun h => (hd.not_ge h).elim⟩
    obtain ⟨l,u,h⟩ := hx d hd
    obtain ⟨S,e⟩ := a.exists_lit hd (shift_mono l le_rfl)
      (by simpa using shift_mono u (le_refl (-d)))
    refine ⟨S,?_,fun _ => e⟩
    rw [max_eq_left hd]
    have z := a.rk_lit hd S
    rw [e,rk_shift,rk_shift,h, EBT.Cell.rk_zero] at z
    linarith
  choose S rS e using hc
  have sat : Saturated S := by
    refine saturated_of_down (len_faithful _) S ?_ rS
    intro d f h
    rcases le_total d 0 with hd|hd
    · exact sb_win_nonpos hd _ _
    have inj : Function.Injective (a.lit (d := d)) :=
      fun _ _ m => le_antisymm (a.lit_le.mp m.le) (a.lit_le.mp m.ge)
    apply inj
    rw [a.lit_push_down hd, e _ (hd.trans h),e _ hd,k d f hd h,
      shift_sup,shift_shift,show d-f + -d = -f by ring]
  obtain ⟨U,g⟩ := (genRedIso L.model).surjective ⟨S,sat⟩
  refine ⟨a.iso.sub U, fun d hd => ?_⟩
  have b := a.lit_genRed hd U
  rw [show genRed d U = S d from congrFun (congrArg Subtype.val g) d,e d hd] at b
  simpa using congrArg (shift · d) b.symm

end OAI.NumberTheory.Langlands
