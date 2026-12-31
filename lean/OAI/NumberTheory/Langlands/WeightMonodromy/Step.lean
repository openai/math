module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Geometry
public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.EchoAPI

/-!
# Steps

Some consequences of the geometry API for steps and ramps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticIntersections

open EN Analysis.Langlands.Square NumberField
open scoped MeasureTheory

variable {G : Geo finiteKit} {K : GField} {p : ℕ} [Fact p.Prime]

lemma Echo.pull_finset_sup {R S : Type} [AddCommGroup R] [AddCommGroup S]
    {ι : Type*} (f : R →+ S) (s : Finset ι) (a : ι → Echo G S) :
    (s.sup a).pull f = s.sup (fun i => (a i).pull f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, pull_bot]
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, pull_sup, ih]

lemma Echo.Fits.digit_up [Echo.API G] {m n : ℕ} {P : Echo G (𝓞 K)}
    (f : P.Fits (digit K p m)) (h : m ≤ n) :
    P.Fits (digit K p n) := by
  apply f.up (digit_surjective K p n)
  intro x hx
  change OKMod.mk K (digitMod p n) x = 0 at hx
  change OKMod.mk K (digitMod p m) x = 0
  rw [OKMod.mk_eq_zero] at *
  exact (Nat.cast_dvd_cast (pow_dvd_pow p h)).trans hx

namespace Slots

variable {S : Slots G K} {J J' : Band K.G} {s s' : Set Angle} {n n' : ℕ} {t t' : ℕ → ℝ} {h h' : ℝ}

lemma step_le_iff {P : Echo G (𝓞 K)} :
    S.step J s n t ≤ P ↔ ∀ i < n, S.box J s (i+1) (t i) ≤ P := by
  simp only [step, Finset.sup_le_iff, Finset.mem_range]

lemma le_step {i : ℕ} (hi : i < n) : S.box J s (i+1) (t i) ≤ S.step J s n t :=
  step_le_iff.mp le_rfl i hi

namespace Geometry

variable {σ : K →+* Cp p} (g : Geometry S σ)
include g

lemma box_mono' (hJ : J ≤ J') (hs : s ≤ᵐ[ω] s') (hn : n ≤ n') (hh : h ≤ h') :
    S.box J s n h ≤ S.box J' s' n' h' :=
  g.box_mono hJ hs hn (hh.trans (le_max_left ..))

lemma box_cold (J s n) (hh : h ≤ 0) : S.box J s n h = ⊥ := by
  apply Echo.bound_zero.mp; simpa only [max_eq_right hh] using g.box_bound J s n h

lemma step_mono (hJ : J ≤ J') (hs : s ≤ᵐ[ω] s') (hn : n ≤ n')
    (ht : ∀ i < n, t i ≤ t' i) :
    S.step J s n t ≤ S.step J' s' n' t' :=
  step_le_iff.mpr fun i hi =>
    (g.box_mono' hJ hs le_rfl (ht i hi)).trans (le_step (hi.trans_le hn))

lemma step_le_box (J s) (ht : ∀ i < n, t i ≤ h) :
    S.step J s n t ≤ S.box J s n h :=
  step_le_iff.mpr fun i hi => g.box_mono' le_rfl .rfl hi (ht i hi)

lemma step_bound (J s) (hh : 0 ≤ h) (ht : ∀ i < n, t i ≤ h) :
    (S.step J s n t).Bound h := by
  refine Echo.Bound.mono ?_ (g.step_le_box J s ht)
  simpa only [max_eq_left hh] using g.box_bound J s n h

lemma step_mul (J s n t) (a : 𝓞 K) :
    (S.step J s n t).pull (AddMonoidHom.mulLeft a) ≤ S.step J s n t := by
  rw [step, Echo.pull_finset_sup]
  exact Finset.sup_mono_fun (fun i _ => g.box_mul _ _ _ _ a)

lemma step_union (J s s' n t) :
    S.step J (s ∪ s') n t = S.step J s n t ⊔ S.step J s' n t := by
  simp_rw [step, g.box_union]
  rw [← Finset.sup_sup]; rfl

lemma step_sup (s n t) (hm : (J ⊔ J').span ≤ Real.log p)
    (hc : Clean K σ (J ⊔ J')) :
    S.step (J ⊔ J') s n t = S.step J s n t ⊔ S.step J' s n t := by
  simp_rw [step, g.box_sup s _ _ hm hc]
  rw [← Finset.sup_sup]; rfl

lemma step_zeroExtend (J s) (hn : n ≤ n') (ht : ∀ i < n, t i = t' i)
    (ht' : ∀ i < n', n ≤ i → t' i ≤ 0) :
    S.step J s n t = S.step J s n' t' := by
  refine le_antisymm (g.step_mono le_rfl .rfl hn fun i hi => (ht i hi).le)
    (step_le_iff.mpr fun i hi => ?_)
  by_cases h : i < n
  · rw [← ht i h]; exact le_step h
  rw [g.box_cold _ _ _ (ht' _ hi (not_lt.mp h))]
  exact bot_le

lemma ramp_le_box (J s n) (hh : 0 ≤ h) : S.ramp J s n h ≤ S.box J s n h :=
  g.step_le_box J s fun i _ => slope_le _ hh i

lemma ramp_bound (J s n) (hh : 0 ≤ h) : (S.ramp J s n h).Bound h :=
  g.step_bound J s hh fun i _ => slope_le _ hh i

lemma ramp_contracts (J s n) (hh : 0 ≤ h) {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) :
    (S.ramp J s n h).ContractsTo r (S.ramp J s n (r*h)) := by
  have e : slope n (r*h) = fun i => r * slope n h i := by ext; exact mul_assoc ..
  simp only [ramp, e]
  exact g.step_contracts _ _ _ ((slope_anti _ hh).antitoneOn _) lo hi

variable [Echo.API G]

lemma box_order_zero (J s h) : S.box J s 0 h = ⊥ :=
  Eq.symm (Echo.eq_of_le_len bot_le (by rw [Echo.len_bot, g.box_len]; simp))

lemma step_const (J s n h) : S.step J s n (fun _ => h) = S.box J s n h := by
  refine le_antisymm (g.step_le_box _ _ fun _ _ => le_rfl) ?_
  cases n with
  | zero => rw [g.box_order_zero]; exact bot_le
  | succ n => exact le_step (Nat.lt_succ_self n)

omit [Echo.API G] in
lemma box_fits_small {J : Band K.G} (s n) {h : ℝ} {b : ℕ}
    (hJ : J.span ≤ b * Real.log p) (hh : h ≤ Real.log p * Real.exp J.left) :
    (S.box J s n h).Fits (digit K p (b*n)) := by
  simpa using g.box_fits s n (k := 0) hJ (by simpa using hh : h ≤ _)

lemma ramp_fits_of_all (za : FitsAll p S) (s n) (hJ : J.span ≤ Real.log p)
    (hh : 0 ≤ h) :
    (S.ramp J s n h).Fits (digit K p n) := by
  have f := za (J := J) s n h (b := 1) (by simpa using hJ)
  exact (f.down (g.ramp_le_box J s n hh)).digit_up (by simp)

end Geometry

open Finset

private lemma ramp_sum₁ (n : ℕ) :
    ∑ i ∈ range n, (↑(n-i) : ℝ) = (n:ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih, Nat.cast_succ]
    ring

private lemma ramp_sum₂ (n : ℕ) :
    ∑ i ∈ range n, (↑(n-i) : ℝ)^2 = (n:ℝ) * (n+1) * (2*n+1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih, Nat.cast_succ]
    ring

lemma sum_slope (hn : n ≠ 0) (h : ℝ) :
    ∑ i ∈ range n, slope n h i = (n+1 : ℝ) * h / 2 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [show slope n h = (fun i => h * (↑(n-i) / n)) from rfl,
      ← mul_sum, ← sum_div, ramp_sum₁]
  field_simp

lemma sum_slope_sq (hn : n ≠ 0) (h : ℝ) :
    ∑ i ∈ range n, slope n h i ^ 2 =
      (n+1 : ℝ) * (2*n+1) * h^2 / (6*n) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [slope, mul_pow, div_pow, ← mul_sum, ← sum_div, ramp_sum₂]
  field_simp

variable {σ : K →+* Cp p}

lemma Geometry.ramp_len (g : Geometry S σ) (J s) (hn : n ≠ 0) (hh : 0 ≤ h) :
    (S.ramp J s n h).len = ω.real s * J.mass * ((n+1) * h / 2) := by
  rw [ramp, g.step_len _ _ _ ((slope_anti n hh).antitoneOn _), ← sum_slope hn]
  simp only [max_eq_left (slope_nonneg n hh _)]

lemma Geometry.ramp_sq (g : Geometry S σ) (J s) (hn : n ≠ 0) (hh : 0 ≤ h) :
    (S.ramp J s n h).sq =
      ω.real s * J.mass * ((n+1) * (2*n+1) * h^2 / (6*n)) := by
  rw [ramp, g.step_sq _ _ _ ((slope_anti n hh).antitoneOn _), ← sum_slope_sq hn]
  simp only [max_eq_left (slope_nonneg n hh _)]

end Slots
end OAI.NumberTheory.Langlands.WeightMonodromy
