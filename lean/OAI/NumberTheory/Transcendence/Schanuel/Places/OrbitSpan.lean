module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ShortSums
public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula
public import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Short integral vectors from the product formula

If the mean logarithmic cost of a family of conjugates is strictly negative, integral vectors
short at every conjugate span the target.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling

open Arith Bornology
open scoped ComplexConjugate

variable {I : Type}

@[expose] public section

def mirror (σ : Arch) : Arch :=
  σ.trans (Complex.conjAe.restrictScalars ℚ)

lemma mirror_apply (σ : Arch) (x : ℂ) : mirror σ x = conj (σ x) := rfl

lemma mirror_twice (σ : Arch) : mirror (mirror σ) = σ := by
  ext x
  simp [mirror_apply]

/-- Orbit dictionary, scaled. -/
def atom (q : I → ℂ) (F : Arch → ℝ) (σ : Arch) : I → ℂ :=
  (Real.exp (-F σ) : ℂ) • (σ ∘ q)

end

variable {q : I → ℂ} {F : Arch → ℝ}

open Polynomial in
lemma gaussian_int {x : ℂ} (hx : x ∈ gaussian) : IsIntegral ℤ x := by
  have hi : IsIntegral ℤ Complex.I := ⟨_, monic_X_pow_sub_C (-1) (show 2 ≠ 0 by decide), by simp⟩
  obtain ⟨a,b,rfl⟩ := mem_gaussian.mp hx
  exact (isIntegral_intCast a).add ((isIntegral_intCast b).mul hi)

lemma gaussian_map {p : I → ℂ} (hp : ∀ i, p i ∈ gaussian) (σ : Arch) :
    σ ∘ p = p ∨ σ ∘ p = conj ∘ p := by
  have h : σ Complex.I ^ 2 = Complex.I ^ 2 := by rw [← map_pow, Complex.I_sq]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · left
    ext i
    obtain ⟨a,b,hi⟩ := mem_gaussian.mp (hp i)
    simp [hi,h]
  · right
    ext i
    obtain ⟨a,b,hi⟩ := mem_gaussian.mp (hp i)
    simp [hi,h]

lemma conj_range (sym : ∀ σ, F (mirror σ) = F σ)
    {a} (ha : a ∈ Set.range (atom q F)) : conj ∘ a ∈ Set.range (atom q F) := by
  obtain ⟨σ,rfl⟩ := ha
  exact ⟨mirror σ, by ext; simp [atom,sym,mirror_apply, -Complex.ofReal_exp]⟩

variable [Fintype I]

lemma move_short (sym : ∀ σ, F (mirror σ) = F σ)
    {g : I → ℂ} (hg : ∀ i, g i ∈ gaussian)
    (h : Short (Set.range (atom q F)) g) (σ : Arch) :
    Short (Set.range (atom q F)) (σ ∘ g) := by
  rcases gaussian_map hg σ with e|e
  · exact e.symm ▸ h
  obtain ⟨K,_,_,hk,x,c,hx,hc,eq⟩ := h
  refine ⟨K, inferInstance, inferInstance, hk, fun k => conj ∘ x k, conj ∘ c,
    fun k => conj_range sym (hx k), fun k => by simpa using hc k, ?_⟩
  rw [e, ← eq]
  ext; simp

lemma dot_arch (sym : ∀ σ, F (mirror σ) = F σ)
    {p : I → ℂ} (hp : ∀ i, p i ∈ gaussian) {c : ℝ}
    (h : ∀ a ∈ Set.range (atom q F), ‖p ⬝ᵥ a‖ ≤ Real.exp c) (σ : Arch) :
    ‖σ (p ⬝ᵥ q)‖ ≤ Real.exp (c + F σ) := by
  have le (a) (ha : a ∈ Set.range (atom q F)) : ‖(σ ∘ p) ⬝ᵥ a‖ ≤ Real.exp c := by
    rcases gaussian_map hp σ with e|e
    · rw [e]; exact h a ha
    rw [e, ← Complex.norm_conj]
    simpa [dotProduct] using h _ (conj_range sym ha)
  have hh := le _ (Set.mem_range_self σ)
  rw [atom, dotProduct_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  rw [Real.exp_add, mul_comm]
  simpa [dotProduct] using hh

public theorem orbit_span [TransferLaws] [Nonempty I]
    (μ : Law) (q : I → ℂ) {G : FinitePlace → ℝ}
    (sym : ∀ σ, F (mirror σ) = F σ)
    (hb : IsBounded (Set.range (atom q F)))
    (fin : ∀ w i, w.abv (q i) ≤ Real.exp (G w))
    (hF : ArchLogBounded F) (hG : FiniteLogBounded G)
    {c : ℝ} (room : 200 * ((Fintype.card I:ℝ)+1)^4 ≤ Real.exp c)
    (neg : c + μ.arch F + μ.fin G < 0) :
    q ∈ Submodule.span ℂ {g | (∀ i, IsIntegral ℤ (g i)) ∧
      ∀ σ : Arch, Short (Set.range (atom q F)) (σ ∘ g)} := by
  apply (Submodule.smul_mem_iff _ (s := (Real.exp (-F 1) : ℂ)) (by exact_mod_cast
    (Real.exp_pos _).ne')).mp
  refine Submodule.span_mono ?_ (dictionary hb (Set.mem_range_self 1) ?_)
  · rintro g ⟨hg,h⟩
    exact ⟨fun i => gaussian_int (hg i), move_short sym hg h⟩
  intro p hp bound
  change _ ⬝ᵥ ((Real.exp _ : ℂ) • q) = _
  rw [dotProduct_smul]
  suffices p ⬝ᵥ q = 0 by rw [this,smul_zero]
  by_contra h
  have a := μ.arch_mono (.log _) ((ArchLogBounded.const c).add hF)
    (fun σ => ((Place.arch σ).abv_le_exp_iff h _).mp
      (dot_arch sym hp (fun x hx => (bound x hx).trans room) σ))
  rw [mean_add, μ.arch_const] at a
  refine neg.not_ge ?_
  rw [← μ.prod (p ⬝ᵥ q)]
  refine add_le_add a (μ.fin_mono (.log _) hG (fun w =>
    ((Place.fin w).abv_le_exp_iff h _).mp
      ((w.nonarch.apply_sum_le_sup Finset.univ_nonempty).trans
        (Finset.sup'_le _ _ (fun i _ => ?_)))))
  rw [map_mul]
  exact (mul_le_of_le_one_left (w.abv.nonneg _)
    (abv_le_one_of_isIntegral w.nonarch (gaussian_int (hp i)))).trans (fin w i)

end OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling
