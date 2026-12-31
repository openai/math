module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Foundation
public import Mathlib.Analysis.Matrix.Normed

/-! # Recover a linear map from approximate point inclusions -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def vec (v : ι → ℤ) : ι → ℝ := fun i => v i

variable {A B : GL ι ℝ} {r δ : ℝ}

local notation "N" => Fintype.card ι
local notation "ofZ" => (Int.castRingHom ℝ)

def NearLattice (A B : GL ι ℝ) (r δ : ℝ) : Prop :=
  ∀ u, ‖A.val *ᵥ vec u‖ ≤ r → ∃ v, ‖A.val *ᵥ vec u - B.val *ᵥ vec v‖ ≤ δ

lemma column_round (ha : ‖A.val‖ ≤ r) (h : NearLattice A B r δ) :
    ∃ Z : Matrix ι ι ℤ, ∀ i, ‖(A.val - B.val * Z.map ofZ) *ᵥ Pi.single i 1‖ ≤ δ := by
  have he (i : ι) : vec (Pi.single i 1) = Pi.single i 1 := by
    ext j
    simp [vec,Pi.single_apply]
  choose col hc using fun i => h (Pi.single i 1)
    ((linfty_opNorm_mulVec _ _).trans (by simpa [he, Pi.norm_single] using ha))
  let Z := Matrix.of fun i j => col j i
  refine ⟨Z,fun i => ?_⟩
  have hz : Z.map ofZ *ᵥ Pi.single i 1 = vec (col i) := by
    simp; rfl
  rw [sub_mulVec, ← mulVec_mulVec,hz,← he]
  exact hc i



lemma col_bound {M : Matrix ι ι ℝ} (h : ∀ i, ‖M *ᵥ Pi.single i 1‖ ≤ δ)
    {x} (hx : ‖x‖ ≤ 1) : ‖M *ᵥ x‖ ≤ N * δ := by
  have he : x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
    ext
    simp [Pi.single_apply]
  rw [he,mulVec_sum]
  rw [show (N:ℝ) * δ = ∑ _i : ι, δ by simp]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [mulVec_smul,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm x i).trans hx)).trans (h i)


lemma round_all (ha : ‖A.val‖ ≤ r) (h : NearLattice A B (2*r) δ)
    {Z : Matrix ι ι ℤ} (hc : ∀ i, ‖(A.val - B.val * Z.map ofZ) *ᵥ Pi.single i 1‖ ≤ δ)
    {x} (hx : ‖A.val *ᵥ x‖ ≤ r) :
    ∃ w, ‖(A.val - B.val * Z.map ofZ) *ᵥ x - B.val *ᵥ vec w‖ ≤ (N+1) * δ := by
  let u : ι → ℤ := fun i => ⌊x i⌋
  have hu : ‖x - vec u‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (le_of_lt (by simpa [vec,u,abs_of_nonneg (Int.fract_nonneg (x i))]
        using (Int.fract_lt_one (x i) : x i - ⌊x i⌋ < 1)))
  have h₁ : ‖A.val *ᵥ vec u‖ ≤ 2*r := by
    rw [two_mul, ← sub_sub_cancel x (vec u), mulVec_sub]
    exact (norm_sub_le ..).trans (add_le_add hx ((linfty_opNorm_mulVec _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hu).trans ha)))
  obtain ⟨v,hv⟩ := h u h₁
  refine ⟨v - Z *ᵥ u,?_⟩
  have he : vec (v - Z *ᵥ u) = vec v - Z.map ofZ *ᵥ vec u := by
    ext; simp [vec,mulVec,dotProduct]
  rw [he,add_mul,one_mul]
  convert! (norm_add_le ..).trans (add_le_add (col_bound hc hu) hv) using 2

  simp only [sub_mulVec, mulVec_sub,mulVec_mulVec]
  abel

lemma escape_lattice {d : ℝ} {x : ι → ℝ}
    (hb : ‖(B⁻¹).val‖ * (3*d) < 1) (hd : 0 < d) (hx : ‖x‖ = 2*d)
    (w) (h : ‖x - B.val *ᵥ vec w‖ ≤ d) : False := by
  have h₁ : ‖B.val *ᵥ vec w‖ ≤ 3*d := by
    nth_rw 1 [← sub_sub_cancel x (B.val *ᵥ vec w)]
    exact (norm_sub_le ..).trans (by linarith)
  have h₂ := ((linfty_opNorm_mulVec (B⁻¹).val _).trans
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))).trans_lt hb
  rw [mulVec_mulVec, Units.inv_mul,one_mulVec] at h₂
  have hw : vec w = 0 := by
    ext i
    have hi : |(w i:ℝ)| < 1 := (norm_le_pi_norm (vec w) i).trans_lt h₂
    have : |w i| < 1 := by exact_mod_cast hi
    rw [abs_lt] at this; simp [vec,show w i = 0 by omega]
  rw [hw,mulVec_zero,sub_zero,hx] at h
  linarith

/-- Geometry-of-numbers recovery. -/
lemma recover (hr : 0 < r) (hp : 0 < δ)
    (ha : ‖A.val‖ ≤ r)
    (hb : ‖(B⁻¹).val‖ * (3 * ((N+1)*δ)) < 1) (h : NearLattice A B (2*r) δ) :
    ∃ Z : Matrix ι ι ℤ,
      ‖1 - B.val * Z.map ofZ * (A⁻¹).val‖ ≤ 2 * ((N+1) * δ) / r := by
  obtain ⟨Z,hc⟩ := column_round (by linarith) h
  refine ⟨Z,?_⟩
  rw [linfty_opNorm_eq_opNorm]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  let E := A.val - B.val * Z.map ofZ
  let y := (A⁻¹).val *ᵥ x
  let d : ℝ := (N+1) * δ
  have hy : A.val *ᵥ y = x := by simp [y,mulVec_mulVec]
  have hd : 0 < d := by unfold d; positivity
  change ‖(1 - B.val * _ * _) *ᵥ x‖ ≤ _
  rw [← A.mul_inv, ← sub_mul, ← mulVec_mulVec]
  change ‖E *ᵥ y‖ ≤ 2 * d / r
  by_contra! he
  let t := 2 * d / ‖E *ᵥ y‖
  have hn : 0 < ‖E *ᵥ y‖ := (show 0 < 2 * d / r by positivity).trans he
  have ht : 0 < t := by unfold t; positivity

  have h₁ : ‖A.val *ᵥ (t • y)‖ ≤ r := by
    rw [mulVec_smul,hy,norm_smul,hx,mul_one,Real.norm_of_nonneg ht.le]
    unfold t
    rw [div_le_iff₀ hn,mul_comm r]
    exact ((div_lt_iff₀ hr).mp he).le
  have h₂ : ‖E *ᵥ (t • y)‖ = 2 * d := by
    rw [mulVec_smul,norm_smul,Real.norm_of_nonneg ht.le,div_mul_cancel₀ _ hn.ne']
  obtain ⟨w,hw⟩ := round_all ha h hc h₁
  exact escape_lattice hb hd h₂ w hw

end OAI.NumberTheory.Langlands.LatticeModifications.Period
