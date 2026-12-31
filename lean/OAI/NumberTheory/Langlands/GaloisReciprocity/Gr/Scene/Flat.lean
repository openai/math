module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Scene.Level
import OAI.NumberTheory.Langlands.RatAPI
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat

/-!
# Box-slot specialization control
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Mixed
open Filter hiding map_inf map_bot
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

namespace Scene

/-- A spare box immediately to the right, of arbitrary mass. -/
private theorem rightBox (D : Box 0.54) {m L : ℝ} (hm : 0 < m) (hL : 0.54 < L) :
    ∃ E : Box 0.54, E.mass = m ∧ Price.Separated L D.band.lo D.band.len E.band.lo E.band.len := by
  let t := D.band.lo + D.band.len
  let u := min 0.54 (L - D.band.len)
  have hu : 0 < u := lt_min (by norm_num) (sub_pos.mpr (D.band.len_le.trans_lt hL))
  let b : FBand 0.54 := ⟨t, t+u, by linarith only [hu], by
    rw [add_sub_cancel_left]; exact min_le_left ..⟩
  refine ⟨⟨b, m / b.len, div_pos hm b.len_pos⟩, div_mul_cancel₀ _ b.len_pos.ne', ?_⟩
  intro y hy j h
  have Lp : 0 ≤ L := by linarith only [hL]
  rcases le_or_gt j 0 with hj|hj
  · exact h.1.not_ge ((add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hj) Lp)).trans hy.2)
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
    have htop : y + j * L ≤ t + u := by
      simpa only [b, FBand.len, add_sub_cancel_left] using h.2
    have ult : u ≤ L - D.band.len := min_le_right ..
    unfold t at htop
    linarith only [hy.1, le_mul_of_one_le_left Lp hj', ult, htop]

theorem leg_box (D : Box 0.54) (g : (⊥ : GField).G) :
    Price.leg D.band.lo D.band.len g D.age = D.profile := by
  let := oneLabel
  rw [Price.leg, FBand.len, add_sub_cancel,
    show ({g} : Set _) = Set.univ from Set.eq_univ_of_forall
      (fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim ..))]
  rfl

variable {C : Base} {X : C.R.Bundle} {P : ScoreProfile → X.Cut} {w : ℝ}

/-- With unit prime weights, cross length is aperture rank. -/
theorem crossLen (p : Nat.Primes) (wt : (C.prime p).weight = 1) (f g : ScoreProfile) (H : ℝ) :
    Price.crossLen (C.pal ⊥) X P (botPrime p) H f g =
    rk (sp X p 0 H (P f) ⊓ sp X p 0 H (P g)) := by
  change _ / (C.prime p).weight = _
  rw [wt, div_one]
  rfl

private theorem disjoint_box
    (h : Price.IsActive (C.pal ⊥) X 1 w P) (p : Nat.Primes)
    (wt : (C.prime p).weight = 1) {D E : Box 0.54}
    (hs : Price.Separated (logPrime p) D.band.lo D.band.len E.band.lo E.band.len)
    (hm : D.mass + E.mass ≤ w) {H : ℝ} (hH : 0 ≤ H) :
    sp X p 0 H (P D.profile) ⊓ sp X p 0 H (P E.profile) = ⊥ := by
  have hb := (h.apex (botPrime p)).separated D.band.lo D.band.len E.band.lo E.band.len
    1 1 D.age E.age
  rw [p_botPrime, leg_box, leg_box] at hb
  have hL := (tapeBandwidth_lt_logPrime p).le
  have hle := hb D.band.len_pos (D.band.len_le.trans hL) E.band.len_pos (E.band.len_le.trans hL)
    hs D.pos.le E.pos.le 0 Profile.Step.zero
    (by rw [Price.Fits, zero_add, Profile.mass_add, D.mass_profile, E.mass_profile]; exact hm)
    H hH
  rw [zero_add, zero_add, crossLen p wt, Profile.mass_zero, mul_zero, mul_zero, add_zero] at hle
  symm
  exact eq_of_le_of_rk_ge bot_le (by rw [rk_sb_bot]; exact hle)

private theorem complement
    (h : Price.IsActive (C.pal ⊥) X 1 w P) (p : Nat.Primes) [(C.prime p).canSpec.Good]
    (wt : (C.prime p).weight = 1) {D E : Box 0.54}
    (hs : Price.Separated (logPrime p) D.band.lo D.band.len E.band.lo E.band.len)
    (hm : D.mass + E.mass = w) (a b) :
    sp X p a b (P D.profile) ⊓ sp X p a b (P E.profile) = ⊥ ∧
    sp X p a b (P D.profile) ⊔ sp X p a b (P E.profile) = ⊤ := by
  have hh : 0 ≤ width a b := le_max_right ..
  have e : width a b = width 0 (width a b) := by nth_rw 2 [width]; rw [sub_zero, max_eq_left hh]
  refine (fun hd => ⟨hd, eq_of_le_of_rk_ge le_top ?_⟩) ?_
  · apply ((C.prime p).translate e _).injective
    rw [map_inf, sp, Specialization.translate_sp, Specialization.translate_sp, map_bot]
    exact disjoint_box h p wt hs hm.le hh

  · rw [← (C.prime p).canSpec.sp_top a b X, ← add_zero (rk (_ ⊔ _)),
      ← rk_sb_bot (X := (C.prime p).reduce a b X.obj), ← hd,
      rk_sup_add_rk_inf]
    unfold sp
    rw [Specialization.rk_sp, Specialization.rk_sp, Specialization.rk_sp,
      h.rk_top, h.rk_slot, h.rk_slot, D.mass_profile, E.mass_profile, ← hm,
      min_eq_right (by linarith only [E.mass_pos]),
      min_eq_right (by linarith only [D.mass_pos])]
    exact le_of_eq (by ring)

variable [∀ i, (A i).R.Coherent]

structure Departed (s : Scene r n) : Prop extends s.Entered where
  weight i p : ((A i).prime p).weight = 1
  unit p : (B.prime p).weight = 1
  rain : ClearRain r

namespace Departed

variable [∀ i, (A i).R.Complete] [∀ i p, ((A i).prime p).canSpec.Good]
  {s : Scene r n} (h : s.Departed)

include h

theorem tests : s.Slots where
  read hw D := h.toEntered.read_slot hw D.profile
  rank D hm := by
    have e := h.toEntered.slot_rank (D.mass_pos.trans hm).le D.profile
    rwa [D.mass_profile, min_eq_right hm.le] at e
  level hw D := h.toEntered.level_slot hw (step_box D)
  ceiling {w} hw D := by
    change ∃ u, (s.rail w).Ceiling U (s.slot w D.profile) u
    rcases lt_or_ge D.mass w with hm|hm
    · rw [← leg_box D 1]
      exact ⟨_, h.toEntered.ceiling hw D.band.len_pos D.band.len_le D.band.lo 1 D.pos hm⟩
    · refine ⟨0, fun t ht => ?_⟩
      filter_upwards [h.toEntered.slot_full hw (f := D.profile) (by rwa [D.mass_profile]),
        (h.ready hw).neutral] with i hi hn
      rw [hi, Bundle.d_top, hn.deg]
      exact EReal.coe_le_coe (neg_nonpos.mpr ht.le)
  flat {w} hw D p a b := by
    have hr := h.ready hw
    have ht := h.level hw
    have hl := h.toEntered.level_slot hw (step_box D)
    rcases le_or_gt w D.mass with hm|hm
    · refine Rail.flat hr (fun i => h.weight i p) ht hl Rail.level_bot ?_
      filter_upwards [h.toEntered.slot_full hw (f := D.profile)
        (by rwa [D.mass_profile])] with i hi
      change s.box w D i = _ at hi
      rw [hi, sp, Specialization.sp_top, Specialization.sp_bot,
        top_inf_eq, top_sup_eq]
      exact ⟨rfl,rfl⟩
    obtain ⟨E, he, hs⟩ := rightBox D (sub_pos.mpr hm) (tapeBandwidth_lt_logPrime p)
    refine Rail.flat hr (fun i => h.weight i p) ht hl
      (h.toEntered.level_slot hw (step_box E)) ?_
    filter_upwards [h.toEntered.active hw] with i hi
    exact complement hi p (h.weight i p) hs (by rw [he, add_sub_cancel]) a b

variable [GoodModelAPI] (hw : 0 ≤ w)

include hw

theorem wet_box (D : Box 0.54) (p a b) :
    (s.rack w).wet p a b (fun i => sp _ p a b (s.box w D i)) =
      sp (s.final.X w) p a b (s.final.box w D) :=
  (h.tests.read hw D).flat h.rain (h.ready hw) (fun i => h.weight i p)
    (h.tests.level hw D) (h.tests.ceiling hw D) (h.tests.flat hw D p a b)

theorem wet_L {j} (hj : 0 ≤ j) (p a b) :
    (s.rack w).wet p a b (fun i => sp _ p a b (s.L w j i)) =
      sp (s.final.X w) p a b ((s.final.node w).L j) := by
  have hd := (h.toPath.read_L hw hj).sweep (h.ready hw) h.rain
    (h.toPath.ceiling_L hw hj) p a b
  rw [mul_zero] at hd
  exact (rdist_eq_zero.mp (hd.antisymm (rdist_nonneg ..))).symm

theorem increment {p} {D : Box 0.54} {t a b}
    (ht : D.age * logPrime p < t) (hle : t ≤ w)
    (hab : a ≤ b) (hs : b - a ≤ (t - D.age * logPrime p) * D.band.lower) :
    sp (s.final.X w) p a b (s.final.box w D) ≤
    sp (s.final.X w) p a b ((s.final.node w).L (Finsupp.single p t)) := by
  have hp : 0 < logPrime p := lt_trans (by norm_num) (tapeBandwidth_lt_logPrime p)
  have hn : 0 ≤ t := ((mul_pos D.pos hp).trans ht).le
  rw [← h.wet_box hw, ← h.wet_L hw (Finsupp.single_nonneg.mpr hn)]
  exact (s.rack w).wet_le (h.ready hw)
    ((h.toEntered.holds hw).mono fun _ hi => hi.increment ht hle hab hs)

end Departed

end Scene

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
