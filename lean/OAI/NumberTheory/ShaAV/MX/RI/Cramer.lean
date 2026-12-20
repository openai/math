module
public import OAI.NumberTheory.ShaAV.MX.RI.Matrix
import OAI.NumberTheory.ShaAV.MX.RI.Approx

/-!
# A short right inverse by Cramer's rule

Let `A` have full row rank, with a right inverse integral locally at
each good finite place. We want a right inverse over the fixed
field, integral at all these places simultaneously, and with a
uniform estimate on its coefficients.

Cramer's rule gives `B` and a nonzero minor `d` with

  A B = d • 1.

The obvious right inverse `B/d` can introduce unwanted
denominators. To avoid this, use instead

  d • Z + B (d⁻¹ • 1 − A Z),

where at each good finite place `Z` approximates `Y/d` to unit
precision for a local integral right inverse `Y`. Then both terms
are integral there since

  d⁻¹ • 1 − A Z = A (Y/d − Z).

As we are over a fixed field and the set of exceptional places is
fixed, the size estimate is straightforward given the adelic
approximation theorem. For `O(a)` rows, ≤ exp a columns and log cost
of entries ≤ a, the right inverse has log cost `O(a²)`.
-/

namespace SAV.MX.RI

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Matrix

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ]
variable {K : Amb} {S : Set Nat.Primes} {a : ℝ}

private lemma minor (A : Matrix ι κ ℂ) (D : Matrix κ ι ℂ)
    (h : A * D = 1) :
    ∃ r : ι → κ, (A.submatrix id r).det ≠ 0 := by
  by_contra! hzero
  let F := (detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap
  apply one_ne_zero (α := ℂ)
  calc
    1 = F (A * D)ᵀ := by
      change 1 = (A * D)ᵀ.det
      rw [det_transpose, h, det_one]
    _ = F (fun j ↦ ∑ k, D k j • Aᵀ k) := by
      congr 1
      funext j i
      simp only [transpose_apply, mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm ..)
    _ = 0 := by
      rw [F.map_sum (fun j k ↦ D k j • Aᵀ k)]
      apply Finset.sum_eq_zero
      intro r _
      rw [F.map_smul_univ (fun j ↦ D (r j) j) (fun j ↦ Aᵀ (r j))]
      change _ • (A.submatrix id r)ᵀ.det = 0
      rw [det_transpose, hzero, smul_zero]

private lemma preinverse (ha : 1 ≤ a) (hi : (Fintype.card ι : ℝ) ≤ a)
    (A : Matrix ι κ ℂ) (hA : Affordable K S a A)
    (hr : ∃ D : Matrix κ ι ℂ, A * D = 1) :
    ∃ (d : ℂ) (B : Matrix κ ι ℂ), d ≠ 0 ∧
      Short K S (2*a^2) d ∧ Affordable K S (3*a^2) B ∧ A * B = d • 1 := by
  classical
  obtain ⟨D,hD⟩ := hr
  obtain ⟨r,hr⟩ := minor A D hD
  let M := A.submatrix id r
  have hM : Affordable K S a M := fun i j ↦ hA i (r j)
  let U : Matrix κ ι ℂ := Matrix.of fun k i ↦ if k = r i then 1 else 0
  have hU : Affordable K S 0 U := by
    intro k i
    simp only [U, of_apply]
    split
    · exact Short.one
    · exact Short.zero
  have hm : A * U = M := by
    ext i j
    simp [mul_apply, U, M]
  have hic : (Fintype.card ι : ℝ) ≤ Real.exp a :=
    hi.trans (by linarith [Real.add_one_le_exp a])
  refine ⟨M.det, U * M.adjugate, hr, hM.det hi, ?_, ?_⟩
  · exact (hU.mul (hM.adjugate hi) hic).mono (by nlinarith)
  · rw [← Matrix.mul_assoc, hm, mul_adjugate]

private noncomputable def repair (d : ℂ) (A : Matrix ι κ ℂ) (B Z : Matrix κ ι ℂ) : Matrix κ ι ℂ :=
  d • Z + B * (d⁻¹ • (1 : Matrix ι ι ℂ) - A * Z)

private lemma mul_repair {d : ℂ} (hd : d ≠ 0) {A : Matrix ι κ ℂ} {B : Matrix κ ι ℂ}
    (hB : A * B = d • 1) (Z : Matrix κ ι ℂ) :
    A * repair d A B Z = 1 := by
  rw [repair, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hB, Matrix.smul_mul,
    Matrix.one_mul, smul_sub, smul_smul, mul_inv_cancel₀ hd, one_smul, add_sub_cancel]

private lemma int_repair {w : World} [Mist.Ultra w.v]
    {d : ℂ} (hd : d ≠ 0) (hd' : w.v d ≤ 1)
    {A : Matrix ι κ ℂ} (hA : IntAt w A)
    {B Y Z : Matrix κ ι ℂ} (hB : IntAt w B)
    (hy : A * Y = 1) (hY : IntAt w Y) (he : IntAt w (Z - d⁻¹ • Y)) :
    IntAt w (repair d A B Z) := by
  have he' : IntAt w (d⁻¹ • Y - Z) := by
    rw [← neg_sub]
    intro i j
    rw [Matrix.neg_apply, AbsoluteValue.map_neg]
    exact he i j
  apply IntAt.add
  · have hz := (he.smul hd').add hY
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hd, one_smul, sub_add_cancel] at hz
    exact hz
  · have hz := hA.mul he'
    rw [Matrix.mul_sub, Matrix.mul_smul, hy] at hz
    exact hB.mul hz

private lemma cost_repair (ha : 1 ≤ a)
    (hi : (Fintype.card ι : ℝ) ≤ Real.exp a)
    (hk : (Fintype.card κ : ℝ) ≤ Real.exp a)
    {d : ℂ} (hd : Short K S a d) (he : Short K S a d⁻¹)
    {A : Matrix ι κ ℂ} (hA : Affordable K S a A)
    {B Z : Matrix κ ι ℂ} (hB : Affordable K S a B) (hZ : Affordable K S a Z) :
    Affordable K S (7*a) (repair d A B Z) := by
  have h : Affordable K S (4*a) (d⁻¹ • (1 : Matrix ι ι ℂ) - A * Z) :=
    ((Affordable.one.smul he |>.mono (by linarith)).sub (hA.mul hZ hk)).mono (by linarith)
  exact (((hZ.smul hd).mono (by linarith)).add (hB.mul h hi)).mono (by linarith)

omit [Fintype ι] in
private lemma approx_matrix [NumberField K] {d : ℂ}
    (ha : 0 ≤ a) (hd : Short K Set.univ a d⁻¹)
    (A : Matrix ι κ ℂ)
    (hl : ∀ p ∉ S, ∀ e : Pad p,
      HasRI (fun x ↦ x ∈ K ∧ (World.fin e).v x ≤ 1) A) :
    ∃ Z : Matrix κ ι ℂ, Affordable K Set.univ (a + |adelicCost K|) Z ∧
      ∀ p ∉ S, ∀ e : Pad p, IsRep K e →
        ∃ Y : Matrix κ ι ℂ, A * Y = 1 ∧ IntAt (.fin e) Y ∧ IntAt (.fin e) (Z - d⁻¹ • Y) := by
  classical
  have hex p (e : Pad p) :
      ∃ Y : Matrix κ ι ℂ, (p ∉ S → A * Y = 1) ∧ ∀ k i, Y k i ∈ K ∧ (World.fin e).v (Y k i) ≤ 1 := by
    by_cases hp : p ∈ S
    · exact ⟨0, fun h ↦ (h hp).elim, fun k i ↦ ⟨K.zero_mem, by simp⟩⟩
    · obtain ⟨Y,hY,h⟩ := hl p hp e
      exact ⟨Y, fun _ ↦ hY, h⟩
  choose Y hY h using hex
  have happ (k : κ) (i : ι) :
      ∃ z, Short K Set.univ (a + |adelicCost K|) z ∧
        ∀ p (e : Pad p), IsRep K e → (World.fin e).v (z - d⁻¹ * Y p e k i) ≤ 1 := by
    apply approx_unit ha
    · exact fun p e ↦ K.mul_mem hd.mem (h p e k i).1
    · intro p e
      rw [map_mul]
      exact (mul_le_of_le_one_right ((World.fin e).v.nonneg _) (h p e k i).2).trans (hd.bound _)
    · filter_upwards [cofinite_integral hd.mem] with p hp e
      rw [map_mul]
      exact mul_le_one₀ (hp e) ((World.fin e).v.nonneg _) (h p e k i).2
  choose Z hZ hZ' using happ
  refine ⟨Matrix.of Z, hZ, fun p hp e he ↦ ?_⟩
  exact ⟨Y p e, hY p e hp, fun k i ↦ (h p e k i).2, fun k i ↦ hZ' k i p e he⟩

public theorem short_right_inverse (K : Amb) [NumberField K]
    {S : Set Nat.Primes} (hS : S.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ],
      ∀ a : ℝ, 1 ≤ a →
      (Fintype.card ι : ℝ) ≤ a → (Fintype.card κ : ℝ) ≤ Real.exp a →
      ∀ A : Matrix ι κ ℂ,
        Affordable K S a A →
        (∃ D : Matrix κ ι ℂ, A * D = 1) →
        (∀ p ∉ S, ∀ e : ℂ ≃+* Cp p,
          HasRI (fun x ↦ x ∈ K ∧ (World.fin e).v x ≤ 1) A) →
        HasRI (Short K S (C * a^2)) A := by
  obtain ⟨c,hc,inv⟩ := exists_inv_cost K hS
  let C := 3 + 2*c + |adelicCost K|
  refine ⟨7*C, by unfold C; positivity, ?_⟩
  intro ι κ _ _ _ a ha hi hk A hA hr hl
  obtain ⟨d,B,hne,hd,hB,hAB⟩ := preinverse ha hi A hA hr
  have hd' := inv (by positivity) hd
  obtain ⟨Z,hZ,hZ'⟩ := approx_matrix (by positivity) hd' A hl
  have hcost : Affordable K Set.univ (7*C*a^2) (repair d A B Z) := by
    have hu : 3*a^2 ≤ C*a^2 :=
      mul_le_mul_of_nonneg_right (by unfold C; linarith [abs_nonneg (adelicCost K)]) (sq_nonneg _)
    have ha' : a ≤ C*a^2 := le_trans (by nlinarith) hu
    have hv : c*(2*a^2) + |adelicCost K| ≤ C*a^2 := by
      have h1 : 1 ≤ a^2 := one_le_pow₀ ha
      unfold C
      nlinarith only [h1, mul_nonneg (abs_nonneg (adelicCost K)) (sub_nonneg.mpr h1)]
    rw [mul_assoc]
    apply cost_repair (ha.trans ha')
    · exact (hi.trans ha').trans (by linarith [Real.add_one_le_exp (C*a^2)])
    · exact hk.trans (Real.exp_le_exp.mpr ha')
    · exact ((hd.scale le_rfl (Set.subset_univ _)).mono (by nlinarith))
    · exact hd'.mono ((le_add_of_nonneg_right (abs_nonneg _)).trans hv)
    · exact (hA.scale le_rfl (Set.subset_univ _)).mono ha'
    · exact (hB.scale le_rfl (Set.subset_univ _)).mono hu
    · exact hZ.mono hv
  refine ⟨repair d A B Z, mul_repair hne hAB Z, fun k i ↦
    ⟨(hcost k i).mem, ?_, (hcost k i).bound⟩⟩
  intro p v hp
  obtain ⟨e,he,hv⟩ := exists_rep K v
  rw [World.v_fin, hv _ (hcost k i).mem, ← World.v_fin]
  obtain ⟨_,hy,hY,he'⟩ := hZ' p hp e he
  exact int_repair hne (hd.integral e hp) (hA.intAt e hp) (hB.intAt e hp) hy hY he' k i

end SAV.MX.RI
