module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas

/-!
# Real slices in complex auxiliary space
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

namespace Canvas

variable {ι : Type} [Fintype ι]

lemma inner_re (x y : Vec ι) : (⟪x, y⟫_ℂ).re = ⟪x, y⟫_ℝ := by
  simp [PiLp.inner_apply]

private def Slice (W : Submodule ℝ (Vec ι)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, (⟪x, y⟫_ℂ).im = 0

private lemma Slice.extend {W : Submodule ℝ (Vec ι)} (h : Slice W) {e : Vec ι}
    (he : ∀ x ∈ W, (⟪x, e⟫_ℂ).im = 0) : Slice (W ⊔ ℝ ∙ e) := by
  intro x hx y hy
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
  simp only [inner_add_left, inner_add_right, inner_scale_left, inner_scale_right, inner_self]
  rw [← inner_conj_symm e b]
  simp only [Complex.conj_im, Complex.ofReal_im, zero_mul, mul_zero, add_zero, neg_zero,
    Complex.add_im, Complex.mul_im, h a ha b hb, he a ha, he b hb]

lemma exists_aux {r : ℕ} (v : Fin r → Vec ι) (hd : r < Fintype.card ι) :
    ∃ e : Vec ι, ‖e‖ = 1 ∧ ∀ i, ⟪v i, e⟫_ℂ = 0 := by
  let K := Submodule.span ℂ (Set.range v)
  have h : Module.finrank ℂ K ≤ Fintype.card (Fin r) := finrank_range_le_card v
  rw [Fintype.card_fin] at h
  have hd' := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace] at hd'
  let i : Fin (Module.finrank ℂ Kᗮ) := ⟨0, by omega⟩
  let e := stdOrthonormalBasis ℂ Kᗮ i
  have he : ‖e‖ = 1 := (stdOrthonormalBasis ℂ Kᗮ).orthonormal.norm_eq_one i
  exact ⟨e, he, fun i => e.property _ (Submodule.subset_span (Set.mem_range_self i))⟩

private lemma perp {W : Submodule ℝ (Vec ι)} (h : Module.finrank ℝ W < Fintype.card ι) :
    ∃ e ∉ W, ∀ x ∈ W, (⟪x, e⟫_ℂ).im = 0 := by
  let u := Module.finBasis ℝ W
  obtain ⟨e, he, hj⟩ := exists_aux (fun i => u i) h
  have hz (x : W) : ⟪(x : Vec ι), e⟫_ℂ = 0 := by
    rw [← u.sum_repr x]
    simp only [Submodule.coe_sum, sum_inner, SetLike.val_smul, inner_scale_left, hj, mul_zero,
      Finset.sum_const_zero]
  refine ⟨e, fun hn => unit_ne he (inner_self_eq_zero.mp (hz ⟨e, hn⟩)), fun x hx => ?_⟩
  exact congrArg Complex.im (hz ⟨x, hx⟩)

lemma real_slice (hd : 4 ≤ Fintype.card ι) {x y : Vec ι} (hxy : (⟪x, y⟫_ℂ).im = 0) :
    ∃ W : Submodule ℝ (Vec ι), x ∈ W ∧ y ∈ W ∧ 4 ≤ Module.finrank ℝ W ∧
      ∀ a b : W, ⟪(a : Vec ι), (b : Vec ι)⟫_ℂ = (⟪a, b⟫_ℝ : ℂ) := by
  have h₁ : Slice (ℝ ∙ x) := by
    rintro a ha b hb
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [inner_scale_left, inner_scale_right, inner_self, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_im]
  have h₂ : Slice ((ℝ ∙ x) ⊔ (ℝ ∙ y)) := h₁.extend fun a ha => by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [inner_scale_left, Complex.mul_im, Complex.ofReal_im, hxy]; ring
  have aux (n : ℕ) (hn : n ≤ 4) :
      ∃ W : Submodule ℝ (Vec ι), x ∈ W ∧ y ∈ W ∧ n ≤ Module.finrank ℝ W ∧ Slice W := by
    induction n with
    | zero =>
      refine ⟨_, Submodule.mem_sup_left ?_, Submodule.mem_sup_right ?_, Nat.zero_le _, h₂⟩ <;>
        exact Submodule.mem_span_singleton_self _
    | succ n ih =>
      obtain ⟨W, hx, hy, hr, h⟩ := ih (by omega)
      by_cases he : n = Module.finrank ℝ W
      · obtain ⟨z, hz, hz'⟩ := perp (W := W) (by omega)
        refine ⟨_, Submodule.mem_sup_left hx, Submodule.mem_sup_left hy, ?_, h.extend hz'⟩
        rw [he]
        apply Submodule.finrank_lt_finrank_of_lt
        exact lt_of_le_not_ge le_sup_left fun hle =>
          hz (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      · exact ⟨W, hx, hy, by omega, h⟩
  obtain ⟨W, hx, hy, hr, h⟩ := aux 4 le_rfl
  exact ⟨W, hx, hy, hr, fun a b => Complex.ext (inner_re (a : Vec ι) (b : Vec ι)) (h _ a.2 _ b.2)⟩

end Canvas
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
