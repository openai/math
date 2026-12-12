module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Representation
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Denominator
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Orbit
public import OAI.NumberTheory.Transcendence.Shared.TuneRoot
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Tuning at the endpoints

We will modify both endpoint jet frames from the sandwich. First lift
the endpoint series matrix by the repetition, and only retain it
exactly up to order `retain` (different at each sample). This keeps
the denominator manageable through the clock representation, while
extending the series by arbitrary integral coefficients. We tune all
higher coefficients to approximate the originals **arbitrarily well**
in one complex embedding; their conjugate sizes don't grow with the
precision, thanks to unrestricted field degree.

The resulting patch:

* costs little in denominator;
* tends to the intended jet matrix at high, as tuning improves;
* at every embedding is obtained from that jet matrix by multiplication
on either side by a correction matrix; this has controlled size, and
its blocks on clocks are filtered.

Cf. paper 6 §i26. Here we tune directly on the underlying series entries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm


open Topology MatrixApprox

lemma den_of_height [Gauge.ScalarCover.{0}] {ι : Type} [Finite ι] (x : ι → qbar)
    {b : ℝ} (h : affineHeight x + 1 ≤ b) :
    ∃ d, Den b d ∧ ∀ i, IsIntegral ℤ (d * x i) := by
  obtain ⟨d,h0,h1,h2,h3⟩ := exists_denom_qbar x
  exact ⟨d, Den.mono ⟨h0,h1,h2⟩ h, h3⟩

abbrev inc : qbar →+* ℂ := algebraMap qbar ℂ

def tuned (s : ℕ) (z : ℂ) : qbar :=
  (tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose

lemma tuned_integral (s : ℕ) (z : ℂ) : IsIntegral ℤ (tuned s z) :=
  (tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.2.1

lemma tuned_small (s : ℕ) {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : ‖z‖ ≤ exp a)
    (σ : qbar →+* ℂ) : ‖σ (tuned s z)‖ ≤ exp (a + 2) := by
  refine ((tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.2.2 σ).trans ?_
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 2, Real.one_le_exp ha]

lemma tuned_limit (z : ℂ) : Tendsto (fun s => inc (tuned s z)) atTop (𝓝 z) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun s => (tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.1)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)

variable {ι Y : Type} [Fintype ι] [Fintype Y] [DecidableEq ι] [DecidableEq Y]
variable {t : Transition ι} {h : Hol ι} {a : ι → ℕ} {b : Y → ℕ}
variable {L c n : ℕ} {p : Pace L} {q : ℝ}

abbrev Clk (p : Pace L) (Y : Type) := (aMask p Y).Idx

/-- Size loss coefficient to use in scheduling. -/
def loss (t : Transition ι) (c : ℕ) : ℝ := Module.finrank ℚ t.K * (c : ℝ)

lemma loss_nonneg (t : Transition ι) (c : ℕ) : 0 ≤ loss t c := by unfold loss; positivity

open PowerSeries

omit [Fintype Y] [DecidableEq Y] in
private def Tame (q : ℝ) (H : Matrix Y Y (PowerSeries qbar)) : Prop :=
  ∀ (σ : qbar →+* ℂ) x y n, ‖σ (coeff n (H x y))‖ ≤ exp (q + q * n)

private structure Apt (q : ℝ) (c : ℕ) (H : Hol Y) : Prop where
  tame : Tame q H.val
  inv : Tame q (H⁻¹).val
  initial (s : ℕ) : ∃ d, Den (c * (s:ℝ) + 1) d ∧
    ∀ x y n, n < s → IsIntegral ℤ (d * coeff n (H.val x y))

open Groups in
private lemma apt_of_light [Gauge.ScalarCover.{0}] [NumberField t.K]
    (hh : Light t c h) : Apt (loss t c) c h := by
  let f (s : ℕ) := fun p : (Bool × ι × ι) × Fin s => coeff p.2 (glEntries h p.1)
  have hb (σ : qbar →+* ℂ) (v) (n : ℕ) :
      ‖σ (coeff n (glEntries h v))‖ ≤ exp (loss t c + loss t c * n) := by
    refine le_trans (Emb.abv_le_numberField ⟨none, σ⟩ (Set.finite_range (f (n+1))) t.K
      (fun g hg i => ⟨i, ((mem_GK _).mp hg _ (hh.inField _ _)).symm⟩)
      (v,⟨n,Nat.lt_succ_self n⟩)) ?_
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (hh.height _) (Nat.cast_nonneg _)).trans
      (le_of_eq (by unfold loss; push_cast; ring))
  refine ⟨fun σ x y => hb σ (false,x,y), fun σ x y => hb σ (true,x,y), fun s => ?_⟩
  obtain ⟨d,hd,hcost⟩ := den_of_height (f s) (add_le_add_left (hh.height s) 1)
  exact ⟨d, hd, fun x y n hn => hcost ((false,x,y),⟨n,hn⟩)⟩

private lemma Tame.lift {H : Matrix ι ι (PowerSeries qbar)} (ht : Tame q H)
    (r : Repeat a b) (hq : 0 ≤ q) : Tame q (r.lift H) := by
  intro σ x y n
  rcases r.entry x y with e|⟨x',y',e⟩
  · rw [e, one_apply]
    have : 1 ≤ exp (q + q * n) := Real.one_le_exp (by positivity)
    split
    · rw [coeff_one]
      split
      · rwa [map_one, norm_one]
      · rw [map_zero, norm_zero]; positivity
    · rw [map_zero, map_zero, norm_zero]; positivity
  · rw [e]
    exact ht ..

private lemma Apt.lift (ha : Apt q c h) (r : Repeat a b) (hq : 0 ≤ q) :
    Apt q c (r.liftGL h) := by
  refine ⟨ha.tame.lift r hq, by rw [← map_inv]; exact ha.inv.lift r hq, fun s => ?_⟩
  obtain ⟨d,hd,h⟩ := ha.initial s
  refine ⟨d,hd,fun x y n hn => ?_⟩
  rw [Repeat.coe_liftGL]
  rcases r.entry x y with e|⟨x',y',e⟩
  · rw [e, one_apply]
    split
    · rw [coeff_one]
      split
      · rw [mul_one]; exact hd.integral
      · rw [mul_zero]; exact isIntegral_zero
    · rw [map_zero, mul_zero]; exact isIntegral_zero
  · rw [e]
    exact h _ _ _ hn

private lemma tuneSlice {H : Hol Y} (ha : Apt q c H) (hq : 0 ≤ q) (k : ℕ) :
    ∃ A : ℕ → Matrix Y Y (PowerSeries qbar),
      (∀ s, Tame (q+2) (A s)) ∧
      (∀ s x y, X ^ k ∣ (A s - H.val) x y) ∧
      (∀ s, ∃ d, Den (c * (k:ℝ) + 1) d ∧
        ∀ x y n, IsIntegral ℤ (d * coeff n (A s x y))) ∧
      ∀ x y n, Tendsto (fun s => inc (coeff n (A s x y))) atTop
        (𝓝 (inc (coeff n (H.val x y)))) := by
  let A s := Matrix.of fun x y => mk fun n =>
    if n < k then coeff n (H.val x y) else tuned s (inc (coeff n (H.val x y)))
  refine ⟨A, fun s σ x y n => ?_, fun s x y => ?_, fun s => ?_, fun x y n => ?_⟩
  · simp only [A, of_apply, coeff_mk]
    split
    · exact (ha.tame σ x y n).trans (Real.exp_le_exp.mpr (by gcongr <;> linarith))
    · exact (tuned_small s (by positivity) (ha.tame inc x y n) σ).trans
        (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  · rw [X_pow_dvd_iff]
    intro n hn
    simp [A, hn]
  · obtain ⟨d,hd,h⟩ := ha.initial k
    refine ⟨d,hd,fun x y n => ?_⟩
    simp only [A, of_apply, coeff_mk]
    split
    · exact h _ _ _ ‹_›
    · exact hd.integral.mul (tuned_integral ..)

  · by_cases hn : n < k
    · simp [A, hn]
    · simpa [A, hn] using tuned_limit (inc (coeff n (H.val x y)))

lemma log_card_le {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 ≤ b)
    (h : (Fintype.card ι : ℝ) ≤ exp b) : Real.log (Fintype.card ι) ≤ b := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with e|e
  · rwa [e, Nat.cast_zero, Real.log_zero]
  · exact (Real.log_le_iff_le_exp (by positivity)).mpr h

omit [DecidableEq Y] in
lemma JetPlan.fee_ge_one (hp : JetPlan p Y c q) : 1 ≤ fee p :=
  le_trans (by exact_mod_cast hp.m_pos) hp.m_ok

omit [DecidableEq Y] in
private lemma frame_size (hp : JetPlan p Y c q) (hn : n ≤ c * M p)
    {A : Samples L → Matrix Y Y (PowerSeries qbar)} {q' : ℝ}
    (hq : 0 ≤ q') (hq' : q' ≤ q+2)
    (h : ∀ i, Tame q' (A i)) (σ : qbar →+* ℂ) :
    MatSmall (fee p) ((frame (aMask p Y) n A).map σ) := by
  intro u v
  rw [map_apply, frame, jetMat_apply]
  split
  · have : (↑((u.2 : ℕ) - v.2) : ℝ) ≤ c * (M p : ℝ) := by
      exact_mod_cast (Nat.sub_le ..).trans (u.2.isLt.le.trans hn)
    refine (rep_series_bound hp.clock σ A hq (fun i => h i σ) _ _ _).trans
      (Real.exp_le_exp.mpr (le_trans ?_ hp.loglog))
    gcongr
    exact hq.trans hq'
  · rw [map_zero, norm_zero]; positivity

abbrev Local (p : Pace L) (Y : Type) (n : ℕ) := Clk p Y × Fin n

/-- A modest-size filtered correction. -/
structure Okay (W : Matrix (Local p Y n) (Local p Y n) ℂ) : Prop where
  small : MatSmall (3 * fee p) W
  filtered (u v) : Clock.Filtered (allowance p) (cut W u v)

/-- Properties of the sequence of tuned frames. -/
structure Patch (T : Matrix (Local p Y n) (Local p Y n) qbar) where
  val : ℕ → Matrix (Local p Y n) (Local p Y n) qbar
  paid (s) : Paid (fee p) (val s)
  limit : Tendsto (fun s => (val s).map inc) atTop (𝓝 (T.map inc))
  left (s) (σ : qbar →+* ℂ) : ∃ W, Okay W ∧ (val s).map σ = W * T.map σ
  right (s) (σ : qbar →+* ℂ) : ∃ W, Okay W ∧ (val s).map σ = T.map σ * W

private lemma okay_of_mul (hp : JetPlan p Y c q) (hn : n ≤ c * M p)
    {A B : Samples L → Matrix Y Y (PowerSeries qbar)} {σ : qbar →+* ℂ}
    (ha : MatSmall (fee p) ((frame (aMask p Y) n A).map σ))
    (hb : MatSmall (fee p) ((frame (aMask p Y) n B).map σ))
    (h : ∀ i x y, X ^ retain p i ∣ (A i * B i - 1) x y) :
    Okay ((frame (aMask p Y) n (A * B)).map σ) where
  small := by
    rw [frame_mul, Matrix.map_mul]
    have hl : Real.log (Fintype.card (Local p Y n)) ≤ fee p := by
      apply le_trans _ hp.m_ok
      apply log_card_le (by positivity)
      simp only [Local, Clk, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Nat.cast_nonneg _))
        hp.slots
    refine (ha.mul hb).mono ?_
    unfold Local Clk at hl
    linarith only [hl]
  filtered u v :=
    (frame_filtered _ n (A * B) (retain_pos p) h
      (fun i => (Nat.div_le_div_right hn).trans (hp.order i)) u v).map σ

private lemma patch_of_apt (hp : JetPlan p Y c q) (hn : n ≤ c * M p)
    {H : Hol Y} (ha : Apt q c H) :
    Nonempty (Patch (frame (aMask p Y) n (fun _ => H.val))) := by
  let T : Samples L → Matrix Y Y (PowerSeries qbar) := fun _ => H.val
  let B : Samples L → Matrix Y Y (PowerSeries qbar) := fun _ => (H⁻¹).val
  have tb (i) : T i * B i = 1 := H.val_inv
  have bt (i) : B i * T i = 1 := H.inv_val
  have tb' : T * B = 1 := funext tb
  have bt' : B * T = 1 := funext bt
  change Nonempty (Patch (frame (aMask p Y) n T))
  choose D hD hdiv hcost hlim using fun i => tuneSlice ha hp.q_ok (retain p i)
  let A (s : ℕ) (i) := D i s
  have hA (s) := frame_size hp hn (A := A s) (add_nonneg hp.q_ok (by norm_num)) le_rfl (fun i => hD i s)
  have hB := frame_size hp hn (A := B) hp.q_ok (le_add_of_nonneg_right (by norm_num))
    (fun _ => ha.inv)
  refine ⟨fun s => frame (aMask p Y) n (A s), fun s => ?_, ?_, fun s σ => ?_, fun s σ => ?_⟩
  · exact (frame_paid _ _ _ _ (fun i => hcost i s)).mono hp.exact_cost
  · exact frame_tendsto _ _ inc hlim
  · refine ⟨_, okay_of_mul hp hn (hA s σ) (hB σ) ?_, ?_⟩
    · intro i x y
      rw [←tb i, ← sub_mul, Matrix.mul_apply]
      exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (hdiv i s x j) _)
    · rw [←Matrix.map_mul, ←frame_mul, mul_assoc, bt', mul_one]
  · refine ⟨_, okay_of_mul hp hn (hB σ) (hA s σ) ?_, ?_⟩
    · intro i x y
      rw [←bt i, ←mul_sub, Matrix.mul_apply]
      exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hdiv i s j y) _)
    · rw [←Matrix.map_mul, ←frame_mul, ← mul_assoc, tb', one_mul]

theorem patchable [Gauge.ScalarCover.{0}] [NumberField t.K]
    (r : Repeat a b) (hh : Light t c h)
    (hp : JetPlan p Y c (loss t c)) (hn : n ≤ c * M p) :
    Nonempty (Patch (jetMat n (run (repTest (aMask p Y) r) h))) := by
  rw [run_repTest]
  rw [←Repeat.coe_liftGL, ←frame]
  exact patch_of_apt hp hn ((apt_of_light hh).lift r hp.q_ok)

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
