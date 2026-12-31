module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Lead
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp

/-!
# Scaling lemmas used for Exchange error terms
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

open Filter Topology

/-- Leading asymptotic, possibly zero. -/
def Grows (d : ℕ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun n => f n / n ^ d) atTop (𝓝 c)

variable {d m : ℕ}

namespace Grows

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem congr (hf : Grows d f a) (h : ∀ᶠ n in atTop, f n = g n) : Grows d g a :=
  Tendsto.congr' (h.mono (by intro n hn; rw [hn])) hf

theorem add (hf : Grows d f a) (hg : Grows d g b) :
    Grows d (fun n => f n + g n) (a+b) := by
  simpa only [Grows, add_div] using Tendsto.add hf hg

theorem sub (hf : Grows d f a) (hg : Grows d g b) :
    Grows d (fun n => f n - g n) (a-b) := by
  simpa only [Grows, sub_div] using Tendsto.sub hf hg

theorem const_mul (hf : Grows d f a) (c : ℝ) :
    Grows d (fun n => c * f n) (c * a) := by
  simpa only [Grows, mul_div_assoc] using Tendsto.const_mul c hf

theorem sum {J : Type*} {s : Finset J} {f : J → ℝ → ℝ} {c : J → ℝ}
    (h : ∀ j ∈ s, Grows d (f j) (c j)) :
    Grows d (fun n => ∑ j ∈ s, f j n) (∑ j ∈ s, c j) := by
  simpa only [Grows, div_eq_mul_inv, Finset.sum_mul] using tendsto_finsetSum s h

theorem of_eq (h : ∀ n : ℝ, 0 < n → f n = n ^ d * a) :
    Grows d f a := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [h n hn]
  field_simp

end Grows

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
  {κ : ℝ} {P B : W → ℝ} {R G : W → ℝ → ℝ}

/-- On an affine ray the leading coefficient ignores the fixed shift. -/
theorem Lead.ray (h : Lead d κ P B) (u v : W) :
    Grows d (fun n => B (u + n • v)) (κ * P v) := by
  obtain ⟨b, hb, h, h0⟩ := h
  rw [← h0]
  have hv : Tendsto (fun n : ℝ => n⁻¹ • u + v) atTop (𝓝 v) := by
    simpa using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := u))).add_const v)
  refine ((hb.tendsto (0,v)).comp (tendsto_inv_atTop_zero.prodMk_nhds hv)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  dsimp only [Function.comp_apply]
  rw [← h _ (inv_pos.mpr hn), inv_inv, smul_add, smul_inv_smul₀ hn.ne']
  rw [inv_pow, inv_mul_eq_div]

/-- Homogeneity on positive rays, hence the expected asymptotic even
if `κ` is zero. -/
theorem Lead.unary (h : Lead d κ P B) (v : W) :
    Grows d (fun n => κ * P (n • v)) (κ * P v) := by
  apply Grows.of_eq
  intro s hs
  refine tendsto_nhds_unique (h.ray 0 (s • v)) ?_
  refine (Tendsto.const_mul _ (Tendsto.comp (h.ray 0 v)
    (tendsto_id.const_mul_atTop hs))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  dsimp only [Function.comp_apply, id_eq]
  rw [smul_smul, mul_comm n s, mul_pow]
  field_simp

omit [ContinuousAdd W] [ContinuousSMul ℝ W] in
theorem ExcLead.toLead (h : ExcLead d m κ R G) :
    Lead d κ (fun p : W × ℝ => R p.1 p.2) (fun p => G p.1 p.2) := by
  obtain ⟨g, hg, h, h0⟩ := h
  exact ⟨fun u p => p.2 ^ m * g u p.1 p.2, (continuous_snd.snd.pow m).mul hg,
    fun u hu p => h u hu p.1 p.2, fun p => h0 p.1 p.2⟩

theorem ExcLead.unary (h : ExcLead d m κ R G) (v : W) :
    Grows d (fun n => κ * R (n • v) n) (κ * R v 1) := by
  simpa using h.toLead.unary (v,1)

theorem ExcLead.ray (h : ExcLead d m κ R G) (u v : W) (c : ℝ) :
    Grows d (fun n => G (u + n • v) (n + c)) (κ * R v 1) := by
  simpa [add_comm c] using h.toLead.ray (u,c) (v,1)

/-- For fixed fees, growth is of lower power. -/
theorem ExcLead.fixed (h : ExcLead (m+m) m κ R G) :
    ∃ c : W → ℝ, ∀ (u v : W) (z : ℝ),
      Grows m (fun n => G (u + n • v) z) (z ^ m * c v) := by
  obtain ⟨g, hg, h, _⟩ := h
  refine ⟨fun v => g 0 v 0, fun u v z => ?_⟩
  have hv : Tendsto (fun n : ℝ => n⁻¹ • u + v) atTop (𝓝 v) := by
    simpa using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := u))).add_const v)
  have hz : Tendsto (fun n : ℝ => n⁻¹ * z) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const z
  refine (((hg.tendsto (0,v,0)).comp (tendsto_inv_atTop_zero.prodMk_nhds
    (hv.prodMk_nhds hz))).const_mul (z ^ m)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  have eq := h _ (inv_pos.mpr hn) (n⁻¹ • u + v) (n⁻¹ * z)
  rw [inv_inv, smul_add, smul_inv_smul₀ hn.ne', mul_inv_cancel_left₀ hn.ne', mul_pow, pow_add] at eq
  dsimp only [Function.comp_apply]
  refine mul_left_cancel₀ (pow_ne_zero m (inv_ne_zero hn.ne')) ?_
  rw [← mul_assoc, ← eq]
  rw [inv_pow, mul_assoc, inv_mul_eq_div _ (G _ _)]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink
