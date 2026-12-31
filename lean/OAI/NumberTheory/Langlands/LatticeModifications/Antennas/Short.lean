module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Extend
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight
import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
import OAI.NumberTheory.Langlands.Probe.Angles

/-! # Shortness from litness

As in Shine.narrow but directly on the probe. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Filter Topology Probe

variable {σ : Type} [Fintype σ] {d : σ → ℕ} {M : Metal}
variable [PricingAPI]

lemma lit_short (m : M.Good) {G : Graph} {X : G.Rep (M.probe d).Obj}
    (x : ∀ i, (M.portrait d).Lit (X.obj i)) : Short X := by
  intro i j
  obtain ⟨a,h⟩ := eventually_atTop.mp
    ((show ∀ᶠ t in atTop, M.ok ((tests ℚ d M.C t).obj (X.obj i)) from x i).and
      (show ∀ᶠ t in atTop, M.ok ((tests ℚ d M.C t).obj (X.obj j)) from x j))
  let b := -real (a+1+1)
  let Z (t : ℝ) (i) := (b i : ℂ) + t * Complex.I
  let l := 𝓝[>] (0 : ℝ)
  have hz : ∀ᶠ t in l, Z t ∈ upper := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro k
    simpa [Z] using ht
  have t k : Tendsto (fun t => Z t k) l (𝓝 (b k : ℂ)) := by
    have f : Continuous fun t => Z t k := by unfold Z; fun_prop
    simpa [Z] using (f.tendsto 0).mono_left (show l ≤ _ from nhdsWithin_le_nhds)
  have lt k : real (a+1) k + b k < 0 := by simp [b,real]
  have rt k : 0 < real (a+1+1+1) k + b k := by simp [b,real]
  have e : (0 : ℝ) < 1/4 := by norm_num
  obtain ⟨s,u,h₁,h₂⟩ := (hz.and
    (((left_tendsto d t hz lt).eventually (gt_mem_nhds e)).and
      ((right_tendsto d t rt).eventually (gt_mem_nhds e)))).exists
  change left _ _ _ < _ at h₁
  change right _ _ _ < _ at h₂
  have q (Y : (M.probe d).Obj)
      (h : ∀ t ≥ a, M.ok ((tests ℚ d M.C t).obj Y)) :
      (M.tariff m d (Z s)).Ioc (-1/4) (1/4) Y := by
    have near (w) (hw : ∀ k, a k < w k) :
        ∀ᶠ x in 𝓝 w,
          M.price.Ge 0 ((tests ℚ d M.C x).obj Y) ∧
          M.price.Low 0 ((tests ℚ d M.C x).obj Y) := by
      have k : ∀ᶠ x in 𝓝 w, ∀ i, a i ≤ x i := eventually_all.mpr
        fun i => (continuous_apply i).continuousAt.eventually (le_mem_nhds (hw i))
      exact k.mono fun x a => M.ok_zero m (h x a)
    have r := model d ⟨_,m.complete⟩
    exact ⟨r.recover_ge (p := 0) u _ ((near (a+1) (by intro; simp)).mono fun _ t => t.1)
      (by linarith only [h₁]),
      (M.tariff m d _).low_mono
        (r.recover_low (p := 0) u _ ((near (a+1+1+1) (by intro; simp; linarith)).mono fun _ t => t.2))
        (by linarith only [h₂])⟩
  exact ⟨_, q _ (fun _ k => (h _ k).1), q _ (fun _ k => (h _ k).2)⟩
