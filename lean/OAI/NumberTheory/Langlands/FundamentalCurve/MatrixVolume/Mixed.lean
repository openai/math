module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TwoTier
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TierProof.Mixing
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TierProof.Commute
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Eliminate
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Critical

/-! Mixed expansion closure. -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


open Tip TierProof

private lemma combine {m M q v v' ε f : ℝ} (hf : 0 < f)
    (hM : 0 < M) (hm : 0 ≤ m) (hle : m ≤ M) (hε : 0 < ε)
    (h : |q*v - f*(q*v')| ≤ (ε/2 / M)*f)
    (h' : (m*q)*v' ≤ ε/2) :
    (m*q)*v ≤ ε*f := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hm
  have h₂ := mul_le_mul_of_nonneg_left h' hf.le
  have h₃ : m * ((ε/2 / M)*f) ≤ (ε/2)*f := by
    rw [← mul_assoc]
    gcongr
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
      (mul_div_cancel₀ _ hM.ne')
  linarith only [h₁,h₂,h₃]

private lemma lengths [Fintype κ] {T : Sq n κ} (hp : Pos T) (a : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ i (k : ℕ) (j : Fin k) (q : ℕ), q ≤ k →
      q * (1 + -exitLength a (pivot T i) k j) ≤ C := by
  obtain ⟨C,hC,h⟩ := exitLength_bound a (finite_range (pivot T)).isCompact
    (by rintro _ ⟨i,rfl⟩; exact hp.pivot i)
  refine ⟨C,hC.le,fun i k j q hq => ?_⟩
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  rw [← sub_eq_add_neg,← neg_sub]
  calc
    _ ≤ q * (C / (k:ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (h _ ⟨i,rfl⟩ k j j.isLt)) (by positivity)
    _ ≤ (k:ℝ) * (C / k) := by gcongr
    _ = C := mul_div_cancel₀ _ hk.ne'

public theorem Laws.mixed (L : Laws A a V) : Mixed A a V where
  limit p := mix_limit L p
  lipschitz p := mix_lip L p
  single h := mix_single L h
  remove u v := mix_remove L _ u v
  twoTier {κ} _ b {T} ht tp {ε} hε := by
    classical
    obtain ⟨n₀,h₀⟩ := uniform_all_short L ht tp (half_pos hε)
    filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 1] with M hM hM'
    intro ι τ _ _ p D u v he hu hv hd pc res
    let m := counts b M
    let N := counts p
    let q := counts (fun i => !(b i))
    have sizes (k) : ∀ x, (N k ∘ u) x = q k x.1 := by simp [N,hu,q,counts]
    have big {k} (hk : n₀ ≤ k) (i) : n₀ ≤ (m*q k) i := by
      cases e : b i <;> simp [m,q,counts,e,hk,hM]
    have pos i : 0 < m i := by cases e : b i <;> simp [m,counts,e]; exact hM'
    have hf := pc.factor_pos a
    have hd' := herm_resid hd u pc
    have key {k} (g : Copies (m*q k) ≃ Copies (N k ∘ u))
        (hg : ∀ x, (g x).1.1 = x.1) :
        (leaves a (N k ∘ u) (residual D u v)).submatrix g g = leaves a (m*q k) T := by
      rw [res]
      exact flatten (sizes k) g hg T a
    constructor
    · rw [mix_remove L p u v hd he hv pc,mul_div_cancel_left₀ _ hf.ne']
      refine le_of_tendsto ((to_mix L _ hd').sub_const _).abs ?_
      filter_upwards [eventually_ge_atTop n₀] with k hk
      obtain ⟨g,hg⟩ := group m _ _ (sizes k)
      change |V.v (leaves a (N k ∘ u) _) - _| ≤ _
      rw [← L.perm g (herm_leaves hd' ..), key g hg]
      exact (h₀ _ (big hk)).1.trans (half_le_self hε.le)
    · have mp : (0:ℝ) < M := Nat.cast_pos.mpr hM'
      obtain ⟨C,hC,hb⟩ := lengths tp a
      obtain ⟨n₁,h₁⟩ := TierProof.commute L he hd pc hC (div_pos (half_pos hε) mp)
      filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop n₁]
        with k hk hk' i s e hp j
      obtain ⟨rfl,g,hg,hp'⟩ := align he (N := N k) (q := q k) (sizes k) i e hp
      let d : Fin ((m*q k) i) ↪ Copies (N k ∘ u) :=
        ⟨fun j => g ⟨i,j⟩,g.injective.comp sigma_mk_injective⟩
      have hq : N k (u (d j).1) = q k i :=
        (sizes k _).trans (congrArg _ (hg ⟨i,j⟩))
      have hle : q k i ≤ (m*q k) i := Nat.le_mul_of_pos_left _ (pos i)
      have hm : (m i : ℝ) ≤ M := by
        exact_mod_cast (show m i ≤ M by cases h : b i <;> simp [m,counts,h,hM'])
      have hy := h₁ (N k) (by simp [N,counts,hv,hk']) e d hp' j (pivot T i)
      rw [hq] at hy
      have hz := (h₀ _ (big hk)).2 i j
      rw [← short_group L (herm_leaves hd' ..) g (key g hg) i d (fun _ => rfl)] at hz
      have castEq : (((m*q k) i) : ℝ) = m i * (q k i : ℝ) := Nat.cast_mul ..
      rw [castEq] at hz ⊢
      exact combine hf mp (by positivity) hm hε (hy (hb i _ j _ hle)) hz

public theorem mixedTheorem : MixedTheorem :=
  ⟨fun L => L.mixed⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
