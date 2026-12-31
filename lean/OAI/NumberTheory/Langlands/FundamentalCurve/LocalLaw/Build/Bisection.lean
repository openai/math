module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Split

/-!
# Bisecting across a cost simplex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology
variable {I : Type} [Fintype I]

def Vec.half (w : Vec I) (i : I) := w.set i (w i/2) (half_pos (w.pos i))

omit [Fintype I] in
@[simp] theorem Vec.half_i (w : Vec I) (i) : w.half i i = w i/2 := w.set_eq ..

omit [Fintype I] in
theorem Vec.half_agree (w : Vec I) (i) : Agree (w.half i) w i := w.agree _ _ _

theorem Vec.half_wide (i : I) : Tendsto (fun w : Vec I => w.half i) atTop atTop := by
  apply Vec.wide
  intro j
  by_cases h : j = i
  · simp only [h,Vec.half_i]
    exact (Vec.tendsto i).atTop_div_const (by norm_num)
  · simp only [show ∀ w : Vec I, w.half i j = w j from fun _ => Vec.half_agree _ _ _ h]
    exact Vec.tendsto _

omit [Fintype I] in
theorem Vec.half_split (w : Vec I) (i) : Split (w.half i) (w.half i) w i :=
  ⟨w.half_agree _,w.half_agree _,by rw [Vec.half_i]; ring⟩

namespace Bisection

variable {z : Vec I} {f : Vec I → ℝ → ℝ}

theorem shorter (z w : Vec I) (i : I) :
    z.linear (w.half i).val = z.linear w.val - z i*w i/2 := by
  classical
  unfold Vec.linear
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),Vec.half_i,
    ← Finset.add_sum_erase _ (fun j => z j*w j) (Finset.mem_univ i)]

  have h : (∑ j ∈ Finset.univ.erase i, z j*w.half i j) = ∑ j ∈ Finset.univ.erase i, z j*w j :=
    Finset.sum_congr rfl fun _ hj => by rw [w.half_agree i _ (Finset.mem_erase.mp hj).1]
  rw [h]; ring

theorem improve
    (step : ∀ (w : Vec I) t i, 2*f w t ≤ f (w.half i) t + f (w.half i) (t-z i*w i/2))
    {C ε : ℝ}
    (bd : ∀ᶠ w in atTop, ∀ t, f w t ≤ C)
    (ends : ∀ᶠ w : Vec I in atTop, ∀ t, (t < 0 ∨ z.linear w.val ≤ t) → f w t ≤ ε)
    (s : Finset I) :
    ∀ᶠ w : Vec I in atTop, ∀ t,
      (t < (∑ j ∈ s, z j*w j)/2 ∨ z.linear w.val - (∑ j ∈ s, z j*w j)/2 ≤ t) →
        f w t ≤ C - (C-ε)*(1/2)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ends
  | @insert i s hi ih =>
    filter_upwards [(Vec.half_wide i).eventually bd,(Vec.half_wide i).eventually ih]
      with w g k
    rw [shorter, show (∑ j ∈ s, z j*w.half i j) = ∑ j ∈ s, z j*w j by
      exact Finset.sum_congr rfl fun j hj => by rw [w.half_agree i j (by rintro rfl; exact hi hj)]] at k
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
    rintro t (h|h)
    · linarith only [step w t i,g t,k (t-z i*w i/2) (.inl (by linarith))]
    · linarith only [step w t i,g (t-z i*w i/2),k t (.inr (by linarith))]

theorem uniform
    (step : ∀ (w : Vec I) t i, 2*f w t ≤ f (w.half i) t + f (w.half i) (t-z i*w i/2))
    {C : ℝ} (bd : ∀ w t, f w t ≤ C)
    (ends : ∀ ε : ℝ, 0 < ε → ∀ᶠ w : Vec I in atTop, ∀ t, (t < 0 ∨ z.linear w.val ≤ t) → f w t ≤ ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in atTop, ∀ t, f w t ≤ ε := by
  let p : ℝ := (1/2)^(Finset.univ : Finset I).card
  let c (n : ℕ) := ε/2 + (C-ε/2)*(1-p)^n
  have g (n) : ∀ᶠ w in atTop, ∀ t, f w t ≤ c n := by
    induction n with
    | zero => simpa [c] using (Eventually.of_forall bd : ∀ᶠ w in atTop, ∀ t, f w t ≤ C)
    | succ n ih =>
      filter_upwards [improve step ih (ends _ (half_pos hε)) Finset.univ] with w hw t
      rw [show c (n+1) = c n - (c n - ε/2)*p by unfold c; rw [pow_succ]; ring]
      exact hw t (by unfold Vec.linear; by_cases h : t < (∑ j, z j*w j)/2; exact .inl h; right; linarith)
  have k : Tendsto c atTop (𝓝 (ε/2)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-p from
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
      (sub_lt_self 1 (by unfold p; positivity))
    simpa using ((h.const_mul (C-ε/2)).const_add (ε/2))
  obtain ⟨n,hn⟩ := (k.eventually (ge_mem_nhds (half_lt_self hε))).exists
  exact (g n).mono fun w hw t => (hw t).trans hn

end Bisection

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
