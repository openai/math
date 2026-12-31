module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.PeelEstimate

/-!
# Collapse from full responses to singleton calibrations
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

open Probability.Langlands

open PeelGeo

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type} [MetricSpace X]


variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {r : ℕ}
  {u : Module.Basis (Fin r) ℂ M} {e : Fin r → Vec ι}

section
omit [DecidableEq ι]

private lemma compatible_basis (u : Module.Basis (Fin r) ℂ M) {A B : M →ₗ[ℂ] Vec ι}
    (h : ∀ i j, ⟪A (u i), B (u j)⟫_ℂ = ⟪u i, u j⟫_ℂ + ⟪A (u i), A (u j)⟫_ℂ) :
    Compatible A B := by
  intro v w
  rw [← u.sum_repr v, ← u.sum_repr w]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h,
    mul_add, Finset.sum_add_distrib]

private lemma scale_compatible (hu : Orthonormal ℂ u) (he : Orthonormal ℂ e)
    {c : Fin r → ℝ} (hc : ∀ i, 0 < c i) :
    ∃ A B : M →ₗ[ℂ] Vec ι, Compatible A B ∧
      (∀ i, A (u i) = c i • e i) ∧
      (∀ i, B (u i) = ((1 + c i ^ 2) / c i) • e i) := by
  refine ⟨u.constr ℂ (fun i => c i • e i),
    u.constr ℂ (fun i => ((1 + c i ^ 2) / c i) • e i), compatible_basis u ?_,
    u.constr_basis ℂ _, u.constr_basis ℂ _⟩
  intro i j
  simp only [Module.Basis.constr_basis, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp hu, orthonormal_iff_ite.mp he, Complex.conj_ofReal]
  split
  · subst j
    have hi : (c i : ℂ) ≠ 0 := by exact_mod_cast (hc i).ne'
    push_cast
    field_simp
  · ring

end

variable [PeelGeo] [CAT0 X] [CompleteSpace X] {p : X} {b : Bath ι p}

private lemma exists_full [Theory] [FiniteDimensional ℂ M] {g : Graph b M}
    (hspan : Submodule.span ℂ {w | ‖w‖ = 1 ∧ Transfers g w} = ⊤)
    (hu : Orthonormal ℂ u) (he : Orthonormal ℂ e) {c : Fin r → ℝ} (hc : ∀ i, 0 < c i) :
    ∃ j : Tits X, dist j 0 ^ 2 = r ∧
      (∀ i, 1 ≤ (g.line (u i) (c i • e i)).tpair j p) ∧
      (∀ i (k : ℝ), c i ^ 2 / (1 + c i ^ 2) * k ≤ j.tpair (b.plus (k • Herm.square (e i))) p) := by
  obtain ⟨A, B, h, hA, hB⟩ := scale_compatible hu he hc
  refine ⟨joint g u A, joint_sq _ _ h.inj, fun i => ?_, fun i k => ?_⟩
  · rw [← hA]
    exact joint_lower_line _ _ h.inj (u.ne_zero _)
  let l := k * c i / (2 * (1 + c i ^ 2))
  have hi := (hc i).ne'
  have hd : 1 + c i ^ 2 ≠ 0 := by positivity
  have hx := joint_cross u hspan h (u i) (l • e i)
  have hcross : Herm.cross (B (u i)) (l • e i) = k • Herm.square (e i) := by
    rw [hB, Herm.cross_smul_real, Herm.cross_comm, Herm.cross_smul_real, Herm.cross_self,
      smul_smul, smul_smul]
    congr 1
    dsimp [l]
    field_simp
  rw [hcross, hA, ← Complex.coe_smul, inner_smul_left, ← Complex.coe_smul l,
    inner_smul_right, orthonormal_iff_ite.mp he, ite_eq_left rfl, mul_one, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hx
  convert hx using 1
  dsimp [l]
  field_simp

private lemma collapse_bound (x j : Tits X) (Q H : Herm ι) (s t v : ℝ)
    (hx : dist x 0 ^ 2 = 1) (hj : dist j 0 ^ 2 = s + 1) (hn : ‖Q‖ ^ 2 = s)
    (hxj : 1 ≤ x.tpair j p)
    (hxQ : 0 ≤ x.tpair (b.plus (-Q)) p)
    (hjQ : s * (t ^ 2 / (1 + t ^ 2)) ≤ j.tpair (b.plus Q) p)
    (hjH : v ≤ j.tpair (b.plus H) p) (hQH : ⟪Q, H⟫_ℝ = 0) :
    v ≤ x.tpair (b.plus H) p + √(2 * s / (1 + t ^ 2)) * ‖H‖ := by
  have he : 2 * s / (1 + t ^ 2) = 2 * s - 2 * (s * (t ^ 2 / (1 + t ^ 2))) := by
    field_simp
    ring
  have h := (geo b).sum_bound x j (b.plus (-Q)) (b.plus H) (2 * s / (1 + t ^ 2)) (by
    rw [he, hx, hj, (geo b).speed, norm_neg, hn, (geo b).symm j x, (geo b).symm _ x]
    linarith only [hxj, hxQ, hjQ, plus_neg (b := b) j Q])
  rw [(geo b).speed, (geo b).plus, inner_neg_left, hQH, neg_zero, add_zero] at h
  exact hjH.trans h

variable [Theory] [FiniteDimensional ℂ M] {g : Graph b M}

private lemma collapse_lower
    (hspan : Submodule.span ℂ {w | ‖w‖ = 1 ∧ Transfers g w} = ⊤)
    (hu : Orthonormal ℂ u) (he : Orthonormal ℂ e) (i : Fin r) (c : ℝ) (hc : 0 < c) (k : ℝ) :
    c ^ 2 / (1 + c ^ 2) * k ≤
      (g.line (u i) (c • e i)).tpair (b.plus (k • Herm.square (e i))) p := by
  let x := g.line (u i) (c • e i)
  let S := Finset.univ.erase i
  let H := k • Herm.square (e i)
  let Q := ∑ j ∈ S, Herm.square (e j)
  have hi (j) : ⟪Q, Herm.square (e j)⟫_ℝ = if j ∈ S then 1 else 0 := by
    have hp (l) : ⟪Herm.square (e l), Herm.square (e j)⟫_ℝ = if l = j then 1 else 0 := by
      rw [Herm.inner_square_square, orthonormal_iff_ite.mp he]
      split <;> simp
    simp [Q, sum_inner, hp]
  have hQH : ⟪Q, H⟫_ℝ = 0 := by simp [H, inner_smul_right, hi, S]
  have hn : ‖Q‖ ^ 2 = S.card := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪Q, ∑ j ∈ S, Herm.square (e j)⟫_ℝ = _
    rw [inner_sum]
    simp [hi]
  have hne : c • e i ≠ 0 := smul_ne_zero hc.ne' (he.ne_zero i)
  have hx : 0 ≤ x.tpair (b.plus (-Q)) p := by
    unfold Q
    rw [← Finset.sum_neg_distrib]
    refine le_trans (Finset.sum_nonneg fun j hj => ?_) (plus_sum ..)
    refine le_trans ?_ ((geo b).lower ..)
    apply g.aux_opp _ (linearIndependent_unique_iff.mpr hne) (he.norm_eq_one j)
    intro _
    rw [← Complex.coe_smul, inner_smul_left, orthonormal_iff_ite.mp he,
      ite_eq_right (Finset.mem_erase.mp hj).1.symm, mul_zero]
  have him : Tendsto (fun t : ℝ => x.tpair (b.plus H) p + √(2 * S.card / (1 + t ^ 2)) * ‖H‖)
      atTop (𝓝 (x.tpair (b.plus H) p)) := by
    have hden : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide))
    simpa only [Real.sqrt_zero, zero_mul, add_zero] using
      (((tendsto_const_nhds (x := 2 * (S.card:ℝ))).div_atTop hden).sqrt.mul_const ‖H‖
      ).const_add (x.tpair (b.plus H) p)
  apply ge_of_tendsto him
  filter_upwards [eventually_gt_atTop 0] with t ht
  let d (j : Fin r) := if j = i then c else t
  obtain ⟨j, hj, hnest, hp⟩ := exists_full hspan hu he (c := d) (by intro j; unfold d; split <;> assumption)
  have hr : (r:ℝ) = S.card + 1 := by
    exact_mod_cast (show r = S.card + 1 by
      simpa [S] using (Finset.card_erase_add_one (Finset.mem_univ i)).symm)
  have di : d i = c := ite_eq_left rfl
  refine collapse_bound x j Q H S.card t _ (line_sq _ _ hne) (hj.trans hr) hn
    (by simpa only [di] using hnest i) hx ?_ (by simpa only [di] using hp i k) hQH
  refine le_trans ?_ (plus_sum j (fun l => Herm.square (e l)) S)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun l hl => ?_
  have dl : d l = t := ite_eq_right (Finset.mem_erase.mp hl).1
  simpa only [dl, mul_one, one_smul] using hp l 1

private lemma collapse
    (hspan : Submodule.span ℂ {w | ‖w‖ = 1 ∧ Transfers g w} = ⊤)
    (hu : Orthonormal ℂ u) (he : Orthonormal ℂ e) (i : Fin r) :
    g.Calibrated (u i) := by
  apply Theory.calibrated_of_tpair _ _ (he.norm_eq_one i)
  intro c hc
  have h₁ := collapse_lower hspan hu he i c hc 1
  have h₂ := collapse_lower hspan hu he i c hc (-1)
  rw [mul_one, one_smul] at h₁
  rw [neg_one_smul] at h₂
  linarith [plus_neg (b := b) (g.line (u i) (c • e i)) (Herm.square (e i))]

private lemma finish (g : Graph b M)
    (hdim : Module.finrank ℂ M ≤ Fintype.card ι)
    (hspan : Submodule.span ℂ {w | ‖w‖ = 1 ∧ Transfers g w} = ⊤)
    (v : M) (hv : ‖v‖ = 1) : g.Calibrated v := by
  have : Nontrivial M := ⟨v, 0, by rintro rfl; simp at hv⟩
  let r := Module.finrank ℂ M
  let i : Fin r := ⟨0, Module.finrank_pos⟩
  have hon : Orthonormal ℂ (({i} : Set (Fin r)).domRestrict (fun _ => v)) := by
    exact ⟨fun _ => hv, fun _ _ h => (h (Subsingleton.elim ..)).elim⟩
  obtain ⟨u, hu⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp [r])
  obtain ⟨L⟩ : Nonempty (Fin r ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa [r])
  rw [← hu i rfl]
  simpa using collapse (u := u.toBasis) hspan (by simp)
    ((EuclideanSpace.basisFun ι ℂ).orthonormal.comp _ L.injective) i

theorem peelOf : Peel where
  calibrated := finish

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
