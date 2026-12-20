module

public import OAI.NumberTheory.RankCircuits.Window.End.Polar
public import OAI.NumberTheory.RankCircuits.Window.End.Hot
public import OAI.NumberTheory.RankCircuits.Window.Lap.End

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color}

lemma Palette.growth (P : Palette) (hp : MixedPoly S θ) (t : ℝ) :
    PowGrowth (P.mixedAvg S θ t) := by
  obtain ⟨C,n,hC,h⟩ := hp
  exact growth_of_poly ⟨C,n,hC,fun d hd => P.mixedAvg_bound _ _ _ (h d hd)⟩

private lemma tiny_jitter (hp : MixedPoly S θ) (k : ℕ) :
    ∀ᶠ X in atTop, ∀ P : Palette, ∀ d ∈ Set.Icc 0 (X^k),
      |jitWeight X * P.mixedAvg S θ (jitter X) d| ≤ X⁻¹ / 4 := by
  obtain ⟨C,n,hC,h⟩ := hp
  have hg : PowGrowth (fun X => C * (1+X^k)^n * X) := by fun_prop
  filter_upwards [eventually_gt_atTop 0,
    hg.decay.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with X hx hx' P d hd
  rw [abs_mul, abs_of_nonneg (jitWeight_nonneg _)]
  have hm := P.mixedAvg_bound _ _ (jitter X) (h d hd.1)
  calc
    _ ≤ exp (-X) * (C * (1+X^k)^n) := by
      have := hd.1
      apply mul_le_mul (jitWeight_le hx.le) (hm.trans _) (abs_nonneg _) (exp_pos _).le
      gcongr
      exact hd.2
    _ ≤ _ := by
      apply le_of_mul_le_mul_right _ hx
      rw [div_mul_eq_mul_div, inv_mul_cancel₀ hx.ne']
      linarith only [hx']

lemma SepBound.weaken {U D : ℝ} {F G} (h : SepBound U D F)
    (hle : ∀ a b d, d ∈ Set.Icc 0 U → G a b d ≤ F a b d) :
    SepBound U D G := by
  intro n s x m σ hx hs hm
  apply le_trans _ (h n s x m σ hx hs hm)
  apply Finset.sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hm _).le (hm _).le)
  apply hle
  obtain ⟨hi,hj,-⟩ := Finset.mem_offDiag.mp hp
  have ⟨hi,hi'⟩ := hx _ hi
  have ⟨hj,hj'⟩ := hx _ hj
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith,by linarith⟩⟩

private lemma CellBound.wide (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hf : KernelFacts S) (hp : MixedPoly S θ) (hp' : MixedPoly S (colored θ χ))
    {spin P X U D c} (h : CellBound S θ χ spin P X U D c 1) (hx : 0 < X)
    (hj : ∀ d ∈ Set.Icc 0 U, |jitWeight X * P.mixedAvg S θ (jitter X) d| ≤ X⁻¹ / 4) :
    SepBound U D (fun a b => Lap.profile S X (P.zCoeff X) (width^2*c)
      (P.angular S θ χ) (mark spin a b)) := by
  have hg (i) : PowGrowth (P.cellAvg X S θ χ i) :=
    (((PowGrowth.const _).mul (growth_of_poly hf.poly_Z)).add
      ((PowGrowth.const _).mul (P.growth hp _))).add ((PowGrowth.const _).mul (P.growth hp' _))
  have he : 0 < X⁻¹ / 4 := by positivity
  obtain ⟨g,hg,hb⟩ := h.gap hS ht (eventually_all.mpr (fun a =>
    eventually_all.mpr (fun b => (hg (mark spin a b)).gap U he)))
  apply (hb.sep ht).weaken
  intro a b d hd
  obtain ⟨hd₀,hd₁⟩ := hd
  have hl := (abs_le.mp (hg a b (g+d) (by linarith) (by linarith))).1
  have hr := (abs_le.mp (hg a b (g-d) (by linarith) (by linarith))).1
  rw [Lap.profile, Palette.echoAvg, one_mul, Palette.cellAvg, Palette.scalar]
  linarith only [hl,hr,(abs_le.mp (hj d ⟨hd₀,hd₁⟩)).1]

lemma z_size : ∀ᶠ X in atTop, ∀ P : Palette, |P.zCoeff X| ≤ X^11 := by
  filter_upwards [eventually_ge_atTop (10^12)] with X hx P
  have hx' : 1 ≤ X := by linarith
  calc
    _ ≤ (2*(bank X * 2))^2 := P.zCoeff_le _
    _ = (4*10^5)^2 * X^8 := by unfold bank; ring
    _ ≤ X^3 * X^8 := by
      gcongr
      exact ((by norm_num : (4*(10:ℝ)^5)^2 ≤ 10^12).trans hx).trans
        (le_self_pow₀ hx' (by decide))
    _ = _ := by ring

theorem CellTests.radial {r} (h : CellTests S θ χ r)
    (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p)) (hf : KernelFacts S) :
    RadialScores S (colored θ χ) r := by
  have hp := mixed_poly hS ht hf h.raw
  rw [show colored θ clear = θ by ext; simp [colored, clear]] at hp
  have hp' := mixed_poly hS ht hf h.twist
  apply radial_of_large S hf hp'
  intro c hc
  obtain ⟨c',hc',k,hk,hl⟩ := h.long c hc
  refine ⟨c',hc',k,hk,?_⟩
  filter_upwards [hl, eventually_gt_atTop 0, z_size, tiny_jitter hp (k+3)]
    with X hl hx hz hj
  let P := Palette.hot hx
  obtain ⟨htest,hrank⟩ := hl P le_rfl (fun a => (radius_mem hx.le a).1) rfl
  refine ⟨P.zCoeff X, P.angular S θ χ, Palette.hot_mean S (colored θ χ) hx, hz P, ?_, ?_⟩
  · apply (htest.wide hS ht hf hp hp' hx (hj P)).weaken
    intro a b d _
    by_cases e : a = b <;> simp [testProf, Lap.profiles, mark, e]
  · apply (hrank.wide hS ht hf hp hp' hx (hj P)).weaken
    intro a b d _
    simp [rankProf, Lap.profiles, mark]

end OAI.NumberTheory.RankCircuits.Window
