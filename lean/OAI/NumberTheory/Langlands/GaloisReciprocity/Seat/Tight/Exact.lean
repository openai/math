module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Range
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Clip
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.Tactic.LinearCombination

/-!
# Exact marginal

Localize the range bound by masks within the first arc and conclude by
dyadic refinement.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Tight

open ArithmeticIntersections _root_.MeasureTheory Filter

variable {R : Arith} {K : Sky} {S : Seat R K} {p : Nat.Primes}
variable {P : S.Peeler} {C : R.Bundle} {e : S.P.Eval p}
variable (t : Tight P e C) {G : Profile K.G} {j : ℤ} {a b w : ℝ}
variable {s : Set K.Z}

private noncomputable def cut (m : MeasurableSet s) : Tight P e C where
  h := t.h
  pane := t.pane
  F := t.F.restrict m
  X := S.crop C (t.F.restrict m) t.X
  read := (t.h.crop t.read _).read
  peels H := by
    have r := t.h.calcG
    refine r.mono (r.inf (t.peels H) (r.slot H (t.F.restrict m) C)) ?_ ?_
    · filter_upwards [eventually_gt_atTop t.F.mass] with w hw
      rw [t.h.crop_mask t.read m hw]
      exact inf_le_inf le_rfl (t.h.slot_mono C (t.F.mass_nonneg.trans hw.le)
        (.of_forall fun z => le_add_of_nonneg_left (H.nonneg z)))
    · filter_upwards [eventually_gt_atTop t.F.mass] with w hw
      exact (t.h.crop_mask t.read m hw).ge

private lemma cut_le (m : MeasurableSet s) :
    (t.cut m).F.toFun ≤ᵐ[K.κ] t.F := restrict_le t.F m

private lemma occ_cut (m : MeasurableSet s) :
    (t.cut m).occ.toFun =ᵐ[K.κ] t.occ.restrict m := by
  filter_upwards [t.h.occ_crop t.read (t.F.restrict m), t.h.occ_support (t.cut m).read]
    with z hz sz
  by_cases k : z ∈ s
  · rw [Profile.coe_restrict, Set.indicator_of_mem k]
    exact hz (by simp [k])
  rw [Profile.coe_restrict, Set.indicator_of_notMem k]
  exact sz (show t.F.restrict m z = _ by simp [k])

private lemma split (m : MeasurableSet s) :
    t.occ.toFun =ᵐ[K.κ] ((t.cut m).occ + (t.cut m.compl).occ).toFun := by
  filter_upwards [t.occ_cut m,t.occ_cut m.compl] with z hz k
  rw [Profile.add_apply, hz, k]
  by_cases h : z ∈ s <;> simp [h]

private lemma r_split (m : MeasurableSet s) : t.r = (t.cut m).r + (t.cut m.compl).r := by
  unfold r
  rw [← Profile.mass_add]
  exact integral_congr_ae (t.split m)

variable [Arith.EvalRank] {M : S.Mask p}

section

variable {B : Profile K.G} (lf : t.F.toFun ≤ᵐ[K.κ] B)
include lf

private lemma k_piece (hw : t.F.mass + G.mass < w) (h : S.Hall p w B)
    (hm : S.Orbital p M) :
    e.elength ((t.sp a b w ⊓ S.aper C w p a b G) ⊓ S.pane C w p a b B M) =
      (t.cut (hm.measurable e)).k G a b := by
  have i := (le_add_of_nonneg_right G.mass_nonneg).trans_lt hw
  have g := h.clip_sp (a:=a) (b:=b) (h.split_widen h.broad lf (t.read.split i)) hm e
  rw [h.recast_mask h.broad lf (t.read.le_slot i), ← h.crop_mask t.read _ i] at g
  rw [inf_right_comm, ← (t.cut (hm.measurable e)).k_eq
    ((add_le_add (mass_le (t.cut_le _)) le_rfl).trans_lt hw)]
  exact (g.inf (e.eeq_refl _)).length

end

private lemma k_split (hm : S.Orbital p M) (G a b) :
    t.k G a b = (t.cut (hm.measurable e)).k G a b + (t.cut (hm.measurable e).compl).k G a b := by
  obtain ⟨w,hw⟩ := exists_gt (t.F.mass + G.mass)
  have h : S.Hall p w (t.F+G) := ⟨t.h.toLaws, t.pane, t.h.hp, by rw [Profile.mass_add]; exact hw.le⟩
  have lf : t.F.toFun ≤ᵐ[K.κ] (t.F+G).toFun := .of_forall fun _ =>
    le_add_of_nonneg_right (G.nonneg _)
  have lg : G.toFun ≤ᵐ[K.κ] (t.F+G).toFun := .of_forall fun _ =>
    le_add_of_nonneg_left (t.F.nonneg _)
  have i := (le_add_of_nonneg_right G.mass_nonneg).trans_lt hw
  have z : S.Zoned C w p a b (t.F+G) (t.sp a b w ⊓ S.aper C w p a b G) :=
    h.inf (h.zone C a b (h.split_widen h.broad lf (t.read.split i)))
      (h.zone C a b (h.split_widen h.broad lg (h.split_slot h.nonneg G)))
  rw [← t.k_eq hw, ← t.k_piece lf hw h hm, ← t.k_piece lf hw h hm.compl,
    ← e.elength_mod, z.2 M hm, ((h.pane_disjoint C a b hm).mono
      inf_le_right inf_le_right).eq_bot, e.elength_bot, add_zero]

omit [Arith.EvalRank] in
private lemma bisect (tw : Twin K p j t.F G) {L U : ℝ}
    (h : ∀ᵐ z ∂K.κ, t.F z ≠ 0 → S.density p j e G z ∈ Set.Icc L U) (v : ℝ) :
    ∃ (M : S.Mask p) (hm : S.Orbital p M),
      (∀ᵐ z ∂K.κ, (t.cut (hm.measurable e)).F z ≠ 0 →
        S.density p j e G z ∈ Set.Icc L v) ∧
      (∀ᵐ z ∂K.κ, (t.cut (hm.measurable e).compl).F z ≠ 0 →
        S.density p j e G z ∈ Set.Icc v U) := by
  let d := {z | S.density p j e G z ≤ v}
  have md : MeasurableSet d := measurableSet_Iic.preimage density_measurable
  have lt : ∀ᵐ z ∂K.κ, t.F.restrict md z ≠ 0 → t.F.restrict md z = t.F z :=
    .of_forall fun z => by by_cases hz : z ∈ d <;> simp [hz]
  obtain ⟨M,hm,k⟩ := S.arc_orbital tw.left_arc lt
  simp only [Profile.coe_restrict] at k
  refine ⟨M,hm,?_,?_⟩
  · filter_upwards [h,k e] with z hz ez n
    change (M e).indicator t.F z ≠ 0 at n
    rw [ez] at n
    have m : z ∈ d := by_contradiction fun f => n (Set.indicator_of_notMem f _)
    rw [Set.indicator_of_mem m] at n
    exact ⟨(hz n).1,m⟩
  · filter_upwards [h,k e] with z hz ez n
    change (M e)ᶜ.indicator t.F z ≠ 0 at n
    have m : z ∈ (M e)ᶜ := by_contradiction fun f => n (Set.indicator_of_notMem f _)
    rw [Set.indicator_of_mem m] at n
    refine ⟨le_of_not_gt (fun lt => n ?_), (hz n).2⟩
    rw [Set.indicator_of_notMem (show z ∉ M e from m),
      Set.indicator_of_mem (show z ∈ d from lt.le)] at ez
    exact ez.symm

private lemma refine_error (tw : Twin K p j t.F G) (tall : S.Tall p j e t.F G (b-a))
    {L U : ℝ} (l : 0 ≤ L) (u : 0 ≤ U)
    (h : ∀ᵐ z ∂K.κ, t.F z ≠ 0 → S.density p j e G z ∈ Set.Icc L U) (n : ℕ) :
    2^n * |t.k G a b - S.contact p j e t.occ G| ≤ (U-L) * t.r := by
  induction n generalizing t L U with
  | zero =>
    rw [pow_zero, one_mul]
    exact t.error_bound tw tall u h
  | succ n ih =>
    obtain ⟨M,hm,x,y⟩ := t.bisect tw h ((L+U)/2)
    have m := hm.measurable e
    have i := t.cut_le m
    have k := t.cut_le m.compl
    have A := ih _ (tw.mono i .rfl) (tall.mono i .rfl le_rfl) l (by positivity) x
    have B := ih _ (tw.mono k .rfl) (tall.mono k .rfl le_rfl) (by positivity) u y
    rw [pow_succ, t.k_split hm, S.contact_congr p j e (t.split m) (.rfl (f:=G.toFun)),
      contact_add_left, add_sub_add_comm, t.r_split m]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    linear_combination 2*A + 2*B

public lemma k_exact (tw : Twin K p j t.F G) (tall : S.Tall p j e t.F G (b-a)) :
    t.k G a b = S.contact p j e t.occ G := by
  obtain ⟨d,hd,h⟩ := density_range (e:=e) (j:=j) G
  by_contra! ne
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    ((d-0) * t.r / |t.k G a b - S.contact p j e t.occ G|) (show (1:ℝ) < 2 from one_lt_two)
  exact ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp hn).not_ge
    (t.refine_error tw tall le_rfl hd (.of_forall fun z _ => h z) n)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Tight
