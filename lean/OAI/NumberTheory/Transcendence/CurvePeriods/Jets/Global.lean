module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Jets.Spec
import OAI.NumberTheory.Transcendence.CurvePeriods.Jets.Local
import OAI.NumberTheory.Transcendence.CurvePeriods.Core.PumpBound
import OAI.NumberTheory.Transcendence.Arith.Gauge.SinglePlace
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Global jet estimate

We detect jets over the completion at the tilted place. If that place
is finite, we are in the trivial-comparison case; here detection is
needed only for nonvanishing. We have to transfer it to the high
chart at the distinguished archimedean place with a lower bound,
which comes from the product formula.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith NumberField MvPolynomial
open Real (exp)

namespace KeyData
open Jets

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
    {i : RootI K} {cmp : Comparison K n} {S : Marks K} (D : KeyData i cmp S)

omit [DecidableEq n] in
private lemma abv_left {F : Type} [Field F] (v : AbsoluteValue F ℝ)
    (P : Matrix n n F) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (z : ℝ), 1 ≤ z → ∀ X : Matrix n n F,
      (∀ j k, v (X j k) ≤ exp (A * z)) → ∀ j k,
      v ((P * X) j k) ≤ exp (B * z) := by
  obtain ⟨b, hb⟩ := Finite.exists_le fun j ↦ ∑ k, v (P j k)
  refine ⟨max 0 b + A, by positivity, ?_⟩
  intro z hz X hX j k
  have h : ∑ t, v (P j t) ≤ exp (max 0 b * z) :=
    (hb j).trans <| (le_max_right ..).trans <|
      (le_mul_of_one_le_right (le_max_left ..) hz).trans <|
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [add_mul, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact (v.sum_le ..).trans (Finset.sum_le_sum fun t _ ↦
    (map_mul v _ _).le.trans (mul_le_mul_of_nonneg_left (hX t k) (v.nonneg _)))

private def localHigh (H : ℕ) (u : S) (X : Matrix n n K) : Matrix n n u.val.Completion :=
  (H : u.val.Completion) • D.eval i u X

private def normalHigh (H : ℕ) (X : Matrix n n K) :
    Matrix n n D.tilt.val.Completion :=
  (H : D.tilt.val.Completion)⁻¹ • (D.eval i D.tilt X)⁻¹

private lemma normalHigh_bound (H : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {w X}, D.Sample w X → ∀ j k,
      ‖D.normalHigh H X j k‖ ≤ exp (A * w) := by
  let P := (H : D.tilt.val.Completion)⁻¹ • (D.test i D.tilt)⁻¹
  obtain ⟨A, hA, h⟩ := abv_left (NormedField.toAbsoluteValue _) P.transpose D.A_pos
  refine ⟨A, hA, fun {w X} hX j k ↦ ?_⟩
  rw [normalHigh, Betti.eval, Matrix.mul_inv_rev, ← mul_smul_comm, ← map_matrix_inv]
  change ‖Matrix.transpose _ k j‖ ≤ _
  rw [Matrix.transpose_mul]
  refine h w (by exact_mod_cast hX.pos) _ ?_ _ _
  intro j k
  rw [Matrix.transpose_apply, Matrix.map_apply]
  change ‖(_ : D.tilt.val.Completion)‖ ≤ _
  rw [Place.norm_algebraMap]
  exact hX.bound_inv _ _ _

private lemma high_mul {H : ℕ} (hH : 0 < H)
    {w X} (hX : D.Sample w X) :
    D.localHigh H D.tilt X * D.normalHigh H X = 1 := by
  have h0 : (H : D.tilt.val.Completion) ≠ 0 := by exact_mod_cast hH.ne'
  rw [localHigh, normalHigh, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ h0, one_smul, Matrix.mul_nonsing_inv]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (D.unit_eval i _ hX.unit)

private lemma normalHigh_norm (H : ℕ) (X : Matrix n n K) (j : n) :
    ‖D.normalHigh H X D.k j‖ =
      ‖(H : D.tilt.val.Completion)‖⁻¹ * D.tiltAbs X j := by
  simp [normalHigh, tiltAbs]

/-! ## Product formula in the algebraic case -/

open Filter

-- Polynomial coefficients after a pump by P times sample matrices.
private lemma exists_lower (P : Matrix n n K) (v : Place K) :
    ∃ A : ℝ, ∀ {ℓ : Type} [Fintype ℓ] (e : n ↪ ℓ)
      (m : ℕ) (w : Fin m → ℕ) (X : Fin m → Matrix n n K),
      (∀ j, D.Sample (w j) (X j)) →
    ∀ d G, G = blockMass e w d →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
      (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp G) →
      coeff d (pump e (fun j ↦ P * X j) f) ≠ 0 →
      exp (-A * G) ≤ v.abv (coeff d (pump e (fun j ↦ P * X j) f)) := by
  let R (u : Place K) (C : ℝ) := ∀ {ℓ : Type} [Fintype ℓ] (e : n ↪ ℓ)
    (m : ℕ) (w : Fin m → ℕ) (X : Fin m → Matrix n n K),
    (∀ j, D.Sample (w j) (X j)) →
    ∀ d G, G = blockMass e w d →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
    (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp G) →
    u.abv (coeff d (pump e (fun j ↦ P * X j) f)) ≤ exp (G * C)
  have hall (u) : ∃ C, R u C := by
    obtain ⟨A, -, hA⟩ := abv_left u.abv P D.A_pos
    refine ⟨1 + A + 2*Fintype.card n, ?_⟩
    intro ℓ _ e m w X hX d G hG f hf
    have wp (j) : (1 : ℝ) ≤ w j := by exact_mod_cast (hX j).pos
    refine (abv_coeff_pump (A := A) (R₀ := 0) (B := G) e u.abv w ?_ ?_).trans ?_
    · intro j a b
      rw [zero_add]
      apply hA _ (wp j)
      by_cases hu : u ∈ S
      · exact (hX j).bound ⟨_, hu⟩
      · intro a b
        exact ((hX j).integral hu a b).trans
          (Real.one_le_exp (mul_nonneg D.A_pos.le (Nat.cast_nonneg _)))
    · intro a _ _ _
      obtain ⟨z, hz, h⟩ := hf a
      rw [hz]
      exact (u.abv_intCast_le z).trans h
    · have hd := selectedDegree_mul_le_blockMass e _ wp d
      rw [one_mul, ← hG] at hd
      rw [← hG, zero_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (Fintype.card n))]
  have he : ∀ᶠ u in cofinite, R u 0 := by
    have ns : ∀ᶠ u in cofinite, u ∉ S := by simpa [eventually_cofinite] using S.finite_set
    have hp : ∀ᶠ u : Place K in cofinite, ∀ j k, u.abv (P j k) ≤ 1 := by
      simp only [eventually_all]
      exact fun j k ↦ Place.eventually_le_one _
    filter_upwards [ns, hp] with u hu hpu
    intro ℓ _ e m w X hX d G hG f hf
    have hn := u.isNonarchimedean (mt S.mem_of_isInf hu)
    let s : Subring K :=
      { carrier := {x | u.abv x ≤ 1}
        one_mem' := (map_one u.abv).le
        mul_mem' := fun {x y} h g ↦ (map_mul u.abv x y).le.trans
          ((mul_le_of_le_one_left (u.abv.nonneg _) h).trans g)
        zero_mem' := (map_zero u.abv).le.trans zero_le_one
        add_mem' := fun h g ↦ (hn _ _).trans (max_le h g)
        neg_mem' := fun h ↦ (u.abv.map_neg _).le.trans h }
    rw [mul_zero, Real.exp_zero]
    refine pump_mem_coeffsSubring e _ (s := s) ?_ ?_ d
    · intro j a b
      rw [Matrix.mul_apply]
      exact sum_mem (fun t _ ↦ mul_mem (hpu a t) ((hX j).integral hu t b))
    · intro a
      obtain ⟨z, hz, -⟩ := hf a
      rw [hz]; exact intCast_mem s z
  obtain ⟨E, hE, h⟩ := Gauge.exists_light_of_eventually hall he
  refine ⟨Gauge.mean E / v.weight - E v, ?_⟩
  intro ℓ _ e m w X hX d G hG f hf hne
  refine le_trans ?_ ((hE.hasMean.const_mul G).lower_bound
    (fun u ↦ h u e m w X hX d G hG f hf) hne v)
  exact (congrArg exp (by ring)).le

omit [Fintype n] [DecidableEq n] in
private lemma map_scale {F L : Type} [Field F] [Field L]
    (g : F →+* L) (H : ℕ) (P : Matrix n n F) :
    ((H : F) • P).map g = (H : L) • P.map g := by
  ext; simp

private lemma transfer (H : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧
    ∀ {ℓ : Type} [Fintype ℓ] (e : n ↪ ℓ) (m : ℕ) (w : Fin m → ℕ)
      (X : Fin m → Matrix n n K),
      (∀ j, D.Sample (w j) (X j)) →
    ∀ d G, G = blockMass e w d →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
      (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp G) →
      exp (-C * G) ≤
        ‖coeff d (pump e (fun j ↦ D.localHigh H D.tilt (X j)) (map (algebraMap K _) f))‖ →
      exp (-A * G) ≤
        ‖coeff d (pump e (fun j ↦ D.HighX H (X j)) (map (i.embedding D.star) f))‖ := by
  rcases D.tilt_case with ht | ⟨hcmp, p, ht⟩
  · refine ⟨C, hC, ?_⟩
    intro ℓ _ e m w X _ d G _ f _ h
    let g := (i.equiv D.star).toRingHom
    have eq : (fun j ↦ D.HighX H (X j)) =
        (fun j ↦ (D.localHigh H (S.inf D.star) (X j)).map g) := by
      funext j
      rw [HighX, High, ht, smul_mul_assoc, localHigh, map_scale, ← D.eval_inf]
      rfl
    rw [eq,
        show i.embedding D.star = g.comp (algebraMap K _) from rfl, ← MvPolynomial.map_map,
        ← map_pump, coeff_map_apply]
    rw [ht] at h
    exact h.trans_eq (i.norm_equiv D.star _).symm
  · let P := (H : K) • D.finiteTest p
    obtain ⟨A, hA⟩ := D.exists_lower P (.inf D.star)
    refine ⟨max C A, hC.trans_le (le_max_left ..), ?_⟩
    intro ℓ _ e m w X hX d G hG f hf h
    have el : (fun j ↦ D.localHigh H (S.fin p) (X j)) =
        (fun j ↦ (P * X j).map (algebraMap K _)) := by
      funext j
      rw [localHigh, D.eval_fin]
      unfold P
      rw [smul_mul_assoc, map_scale]
    have ec : (fun j ↦ D.HighX H (X j)) =
        (fun j ↦ (P * X j).map (i.embedding D.star)) := by
      have cm : cmp.mat D.star = 1 := by rw [congrArg Comparison.mat hcmp, Comparison.mat_one]

      funext j
      unfold P
      rw [HighX, High, ht, Betti.chart, cm, Matrix.transpose_one, mul_one,
        Matrix.map_mul, map_scale, D.map_finiteTest]
    rw [ht, el, ← map_pump, coeff_map_apply] at h
    rw [ec, ← map_pump, coeff_map_apply, i.norm_embedding]
    refine le_trans ?_ (hA e m w X hX d G hG f hf ?_)
    · have h0 : 0 ≤ G := hG ▸ blockMass_nonneg ..
      gcongr
      exact le_max_right ..
    · intro hz
      rw [hz, map_zero, norm_zero] at h
      exact (Real.exp_pos _).not_ge h

end

end KeyData

/-! ## Assembly -/

open Jets

public theorem JetEstimate.assemblyStep : JetEstimate where
  detect := by
    intro K _ _ n _ _ i cmp S D H hH
    obtain ⟨A, hA, hb⟩ := D.normalHigh_bound H
    obtain ⟨C, hC, ht⟩ := D.transfer H (3+D.A+A+5) (by have := D.A_pos; positivity)
    refine ⟨C, hC, ?_⟩
    intro m δ hδ
    have hint : Slice.IntegerBound D.tilt.val.Completion := by
      intro z hz
      simpa only [← Place.norm_algebraMap, map_intCast]
        using D.tilt.val.one_le_abv_intCast_mul hz
    obtain ⟨c, hc, hc1, B, hB, h⟩ :=
      Slice.detect hint n D.a_pos D.A_pos A m hδ
    refine ⟨c, hc, hc1, B, hB, ?_⟩
    intro w X hX hw hr ℓ _ e β G hG hg hgw f hβ hf hf'
    obtain ⟨f, rfl⟩ : f ∈ (map (i.embedding D.star)).range := by
      rw [range_map_eq_coeffsSubring]
      intro d
      obtain ⟨z, hz⟩ := hf d
      rw [hz]
      exact ⟨(z : K), map_intCast _ _⟩
    have hcoeff d : ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp (c*G) := by
      obtain ⟨z, hz⟩ := hf d
      refine ⟨z, (i.embedding D.star).injective ?_, ?_⟩
      · rw [← coeff_map_apply, hz, map_intCast]
      · simpa [hz, Int.norm_eq_abs] using hf' d
    let g := map (algebraMap K D.tilt.val.Completion) f
    have hgcoeff d : ∃ z : ℤ, coeff d g = z ∧ ‖z‖ ≤ exp (c*G) := by
      obtain ⟨z, hz, hz'⟩ := hcoeff d
      exact ⟨z, by rw [show g = map _ f from rfl, coeff_map_apply, hz, map_intCast], hz'⟩
    have hgβ : coeff β g ≠ 0 := by
      simpa [g, coeff_map_apply] using hβ
    obtain ⟨d, hd, hlane, hloc⟩ := h w hw hr ⟨e, D.y, D.z, D.yz⟩ D.k
      _ _ (fun j ↦ D.high_mul hH (hX j)) (fun j ↦ hb (hX j))
      (fun j a ↦ by
        rw [D.normalHigh_norm, D.normalHigh_norm]
        exact mul_le_mul_of_nonneg_left ((hX j).tilt_max a) (by positivity))
      (fun j ↦ by
        have h0 : (H : D.tilt.val.Completion) ≠ 0 := by exact_mod_cast hH.ne'
        rw [D.normalHigh_norm, D.normalHigh_norm, mul_div_mul_left _ _ (by simp [h0])]
        exact ⟨(hX j).tilt_lo, (hX j).tilt_hi⟩)
      β G hG hg hgw g hgβ hgcoeff
    refine ⟨d, hd, hlane, ht e m w X hX d G (hG.trans (hd.blockMass_eq w)) f ?_ hloc⟩
    intro a
    obtain ⟨z, hz, hm⟩ := hcoeff a
    exact ⟨z, hz, hm.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left (by linarith) hc1))⟩

end OAI.NumberTheory.Transcendence.CurvePeriods
