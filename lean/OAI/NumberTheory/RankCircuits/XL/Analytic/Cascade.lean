module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Pattern

/-!
# Weighted Eisenstein series

Sum with arbitrary bounded coefficients indexed by rows.
In weight 12, divide by discriminant to get functions with the
desired growth.

As for ordinary Eisenstein series; cf. Mathlib
NumberTheory/ModularForms/EisensteinSeries.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace Rain

open Auto Filter Topology UpperHalfPlane EisensteinSeries ModularForm
open scoped Matrix Manifold
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

abbrev Row := Fin 2 → ℤ
def Seed (b : Row → ℂ) := ∀ i, ‖b i‖ ≤ 1

variable (b : Row → ℂ)

def rain (τ : ℍ) : ℂ := ∑' i, b i * eisSummand 12 i τ

def stream := rain b * discriminant⁻¹

lemma strip (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ u, Summable u ∧ ∀ b, Seed b → ∀ τ ∈ verticalStrip A B,
      ∀ i, ‖b i * eisSummand 12 i τ‖ ≤ u i := by
  let z : ℍ := ⟨⟨A,B⟩,hB⟩
  refine ⟨_,(summable_one_div_norm_rpow (show (2:ℝ) < 12 by norm_num)).mul_left
    (r z ^ (-(12 : ℝ))), fun b hb τ ht i => ?_⟩
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans ?_
  rw [eisSummand,norm_zpow,← Real.rpow_intCast]
  simpa using summand_bound_of_mem_verticalStrip (show (0:ℝ) ≤ 12 by norm_num) i hB ht

variable {b} in
lemma rain_holo (h : Seed b) : MDiff (rain b) := by
  have hi : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  apply mdifferentiable_iff.mpr
  apply SummableLocallyUniformlyOn.differentiableOn
      (f := fun i z => b i * eisSummand 12 i (ofComplex z)) hi
  · apply SummableLocallyUniformlyOn_of_locally_bounded hi
    intro K hK hk
    obtain ⟨A,B,hB,p⟩ := subset_verticalStrip_of_isCompact
      (hk.image_of_continuousOn (fun _ hz =>
        (mdifferentiableAt_ofComplex (hK hz)).continuousAt.continuousWithinAt))
    obtain ⟨u,hu,q⟩ := strip A hB
    exact ⟨u,hu,fun i z hz => q b h _ (p ⟨z,hz,rfl⟩) i⟩
  · exact fun i z hz => ((eisSummand_extension_differentiableOn 12 i).differentiableAt
      (hi.mem_nhds hz)).const_mul _

def pushRow (i : Row) (γ : SG) : Row := i ᵥ* γ

lemma row_mul (i : Row) (γ δ : SG) : pushRow i (γ * δ) = pushRow (pushRow i γ) δ := by
  unfold pushRow; rw [Matrix.vecMul_vecMul]; rfl

lemma row_one (i : Row) : pushRow i 1 = i := by simp [pushRow]

def reindex (γ : SG) : Row ≃ Row where
  toFun i := pushRow i γ
  invFun i := pushRow i γ⁻¹
  left_inv i := by dsimp; rw [← row_mul,mul_inv_cancel,row_one]
  right_inv i := by dsimp; rw [← row_mul,inv_mul_cancel,row_one]

def chute (γ : SG) (i : Row) := b (pushRow i γ⁻¹)


lemma chute_adj (γ : SG) (i : Row) : chute b γ (pushRow i γ) = b i := by
  rw [chute,← row_mul,mul_inv_cancel,row_one]

lemma rain_action (γ : SG) (τ : ℍ) :
    rain b (γ • τ) = denom γ τ ^ (12:ℤ) * rain (chute b γ) τ := by
  rw [rain,rain,← tsum_mul_left,← (reindex γ).tsum_eq (fun i => _ * (chute b γ i * _))]
  apply tsum_congr
  intro i
  rw [eisSummand_SL2_apply,show reindex γ i = pushRow i γ from rfl,chute_adj]
  exact mul_left_comm ..

lemma stream_action (γ : SG) (τ : ℍ) :
    stream b (γ • τ) = stream (chute b γ) τ := by
  have e : discriminant (γ • τ) = denom γ τ ^ (12:ℤ) * discriminant τ :=
    SlashInvariantForm.slash_action_eqn' CuspForm.discriminant (γ := γ) (by exact ⟨γ,rfl⟩) τ
  simp only [stream,Pi.mul_apply,Pi.inv_apply,e,rain_action,mul_inv_rev]
  have ne := denom_ne_zero γ τ
  field_simp

lemma stream_scalar {γ : SG} {c : ℂ} (h : ∀ i, chute b γ i = c * b i) (τ : ℍ) :
    stream b (γ • τ) = c * stream b τ := by
  have e : rain (chute b γ) τ = c * rain b τ := by
    simp only [rain,h,mul_assoc,tsum_mul_left]
  rw [stream_action,stream,stream,Pi.mul_apply,Pi.mul_apply,e,mul_assoc]

variable {b} (h : Seed b)
include h

lemma Seed.chute (γ : SG) : Seed (chute b γ) := fun _ => h _

lemma stream_holo : MDiff (stream b) := (rain_holo h).mul weakDinv.holo

open ModularGroup

lemma rain_bounded : IsBoundedAtImInfty (rain b) := by
  obtain ⟨u,hu,q⟩ := strip 1 one_pos
  refine isBoundedAtImInfty_iff.mpr ⟨∑' i, u i,1,fun τ ht => ?_⟩
  obtain ⟨n,hn⟩ := ModularGroup_T_zpow_mem_verticalStrip τ Nat.zero_lt_one
  rw [Nat.cast_one,Nat.cast_one,one_mul] at hn
  have d (k : ℤ) (z : ℍ) : denom (show SG from T ^ k) z = 1 := by simp [denom, -map_zpow, coe_T_zpow]
  rw [← inv_smul_smul (T^n) τ,← zpow_neg,rain_action,d,one_zpow,one_mul]
  exact tsum_of_norm_bounded hu.hasSum (q _ (h.chute _) _ (verticalStrip_anti_right _ ht hn))

lemma stream_slow : Slow (stream b) := by
  obtain ⟨n,hn⟩ := weakDinv.expands.slow
  exact ⟨n,by rw [stream,mul_assoc]; exact (rain_bounded h).mul hn⟩

lemma stream_tilt (γ : SG) : Slow (FieldChart.tilt (stream b) γ) := by
  have e : FieldChart.tilt (stream b) γ = stream (chute b γ⁻¹) := by
    funext τ; rw [FieldChart.tilt,← map_inv,sgQ_smul,stream_action]
  rw [e]
  exact stream_slow (h.chute _)

omit h

def south : Row := ![0,1]

private def high (n : ℕ) : ℍ := ⟨⟨0,n+1⟩,by simp; positivity⟩

private lemma drop (i : Row) (hi : i 0 ≠ 0) :
    Tendsto (fun n => eisSummand 12 i (high n)) atTop (𝓝 0) := by
  let L (n : ℕ) : ℂ := i 0 * (high n : ℂ) + i 1
  have g : Tendsto (fun n => |(L n).im|) atTop atTop := by
    have p : (0 : ℝ) < |(i 0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hi)
    have a (n : ℕ) := abs_of_nonneg (show (0 : ℝ) ≤ n+1 by positivity)
    simpa [L,high,UpperHalfPlane.im,abs_mul,a] using
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop p
  have t := tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp
      (tendsto_atTop_mono (fun n => Complex.abs_im_le_norm (L n)) g))
  change Tendsto (fun n => L n ^ (-↑(12 : ℕ) : ℤ)) _ _
  simp only [zpow_neg,zpow_natCast]
  simpa using t.pow 12

private lemma tail (i : Row) (h : i 0 = 0 → b i = 0 ∨ b i = 1)
    (hs : i = south → b i = 1) :
    ∃ c : ℂ, 0 ≤ c.re ∧ (i = south → c = 1) ∧
      Tendsto (fun n => b i * eisSummand 12 i (high n)) atTop (𝓝 c) := by
  by_cases e : i = south
  · exact ⟨1,by simp,fun _ => rfl,by rw [hs e]; simp [e,south,eisSummand]⟩
  by_cases hi : i 0 = 0
  · rcases h hi with t|t
    · exact ⟨0,by simp,by simp [e],by simp [t]⟩
    · refine ⟨↑((i 1 : ℝ) ^ (-(12:ℤ))),?_,by simp [e],?_⟩
      · rw [Complex.ofReal_re,zpow_neg,inv_nonneg]
        exact Even.zpow_nonneg (by decide) _
      · simp [t,eisSummand,hi]
  · exact ⟨0,by simp,by simp [e],by simpa using (drop i hi).const_mul (b i)⟩

include h

lemma stream_ne (hp : ∀ i, i 0 = 0 → b i = 0 ∨ b i = 1)
    (hs : b south = 1) :
    stream b ≠ 0 := by
  intro he
  choose c hc hs' t using (fun i => tail i (hp i) (by rintro rfl; exact hs))
  obtain ⟨u,hu,g⟩ := strip 1 one_pos
  have m n := g b h (high n) (by
    change |(0 : ℝ)| ≤ 1 ∧ 1 ≤ (n : ℝ) + 1
    simp)
  have s : Summable c := hu.of_norm_bounded (fun i =>
    le_of_tendsto' (t i).norm (fun n => m n i))
  have e (τ) : rain b τ = 0 := by
    simpa [stream,discriminant_ne_zero] using congrFun he τ
  have l : Tendsto (fun n => rain b (high n)) atTop (𝓝 (∑' i, c i)) :=
    tendsto_tsum_of_dominated_convergence hu t (Eventually.of_forall m)
  simp only [e] at l
  have z := tendsto_nhds_unique l tendsto_const_nhds
  have r := Complex.hasSum_re s.hasSum
  have p := r.summable.le_tsum south (fun j _ => hc j)
  rw [hs' _ rfl,r.tsum_eq,z] at p
  norm_num at p

end Rain
end OAI.NumberTheory.RankCircuits.XL.Analytic
