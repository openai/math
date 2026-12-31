module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ExactSamples
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Certifying Gaussian combinations

If a strip pair can be realized locally (on finite coordinate sets) by
Gaussian scores on rank-one tensors, it has the required coupling.
The scores needn't be given jointly, except through their pairings.
-/

@[expose] public section

noncomputable section

open ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Samples

variable {A : Type} [CompleteLattice A] [Ranked A]
  {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- Gaussian representation on rank one. -/
structure Representation (A M : Type) [CompleteLattice A] [Ranked A]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] where
  E : Type
  [normed : NormedAddCommGroup E]
  [space : InnerProductSpace ℂ E]
  eval : M → E → Score2 A
  pair (v u : M) (e f : E) :
    (eval v e).npair (eval u f) = 2 * (⟪v, u⟫_ℂ * ⟪f, e⟫_ℂ).re
  law (v : M) (e : E) :
    let W := eval v e
    W.nlaw = gaussianReal 0 (W.npair W).toNNReal

attribute [instance] Representation.normed Representation.space

/-- Evaluation at orthonormal auxiliary vectors (with signs and phase).
We allow a finite set of times. -/
structure TimeFrame (A M : Type) [CompleteLattice A] [Ranked A]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (s : Finset ℕ) extends Representation A M where
  basis : ℕ → E
  inner (i j) : i ∈ s → j ∈ s → ⟪basis i, basis j⟫_ℂ = if i = j then 1 else 0

variable {s : Finset ℕ} {v w : M} {X Y : Strip A}

def TimeFrame.Realizes (F : TimeFrame A M s) (X : Strip A) (v : M) : Prop :=
  ∀ (i : ℕ × Bool), i.1 ∈ s → ∀ b,
    X i b = F.eval v (((sign b : ℂ) * conj (phase i.2)) • F.basis i.1)

namespace Representation

variable (R : Representation A M)

lemma symm_pair (v w : M) (e f : R.E) :
    (R.eval v e).npair (R.eval w f) = (R.eval w f).npair (R.eval v e) := by
  rw [R.pair, R.pair, ← Complex.conj_re, map_mul, inner_conj_symm, inner_conj_symm]

lemma add_pair (v w u : M) (e f : R.E) :
    (R.eval (v + w) e).npair (R.eval u f) =
      (R.eval v e).npair (R.eval u f) + (R.eval w e).npair (R.eval u f) := by
  rw [R.pair, R.pair, R.pair, inner_add_left, add_mul, Complex.add_re, mul_add]

lemma move_pair (v u : M) (z : ℂ) (e f : R.E) :
    (R.eval (z • v) e).npair (R.eval u f) =
      (R.eval v (conj z • e)).npair (R.eval u f) := by
  rw [R.pair, R.pair, inner_smul_left, inner_smul_right, mul_comm (conj z), mul_assoc]

lemma sum_pair {ι : Type} (s : Finset ι) (v u : M) (a : ι → ℝ) (e : ι → R.E) (f : R.E) :
    (R.eval v (∑ i ∈ s, (a i : ℂ) • e i)).npair (R.eval u f) =
      ∑ i ∈ s, a i * (R.eval v (e i)).npair (R.eval u f) := by
  simp only [R.pair, inner_sum, inner_smul_right, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm _ (a i : ℂ), Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_left_comm _ (a i)]

lemma normalCombo {ι : Type} {Z : ι → Bool → Score2 A} {s : Finset ι} {a : ι → ℝ}
    (hZ : ∀ i ∈ s, ∀ b, ∃ u f, Z i b = R.eval u f)
    (v : M) (e : R.E) (ht : ∀ u f, (R.eval v e).npair (R.eval u f) =
      ∑ i ∈ s, a i * (Z i false).npair (R.eval u f)) :
    NormalCombo Z s a := by
  refine ⟨R.eval v e, R.law v e, ?_, ?_⟩
  · intro i hi b
    obtain ⟨u, f, h⟩ := hZ i hi b
    rw [h]
    exact ht u f
  · refine (ht v e).trans ?_
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨u, f, h⟩ := hZ i hi false
    rw [h, R.symm_pair]

end Representation

theorem coupling_of_realized
    (h : ∀ s, ∃ F : TimeFrame A M s, F.Realizes X v ∧ F.Realizes Y w) :
    Coupling ⟪v, w⟫_ℂ X Y where
  gram i j b c := by
    obtain ⟨F, hX, hY⟩ := h {i.1, j.1}
    rw [hX i (by simp), hY j (by simp), F.pair, inner_smul_left, inner_smul_right,
      F.inner j.1 i.1 (by simp) (by simp)]
    simp only [eq_comm (a := j.1)]
    split
    · rw [mul_one, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      have e (x y z : ℂ) (b c : ℝ) :
          (x * (c * y * (b * z))).re = b * c * (z * y * x).re := by
        rw [show x * (c * y * (b * z)) = ((b * c : ℝ) : ℂ) * (z * y * x) by
          rw [Complex.ofReal_mul]; ring]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [e]
      simp only [mul_assoc]
    · simp only [mul_zero, Complex.zero_re]
  normal p q s a := by
    obtain ⟨F, hX, hY⟩ := h s
    refine F.normalCombo ?_ (phase p • v + phase q • w)
      (∑ i ∈ s, (a i : ℂ) • F.basis i) ?_
    · rintro ⟨i, _ | _⟩ hi b
      · exact ⟨_, _, hX (i, p) (Finset.mem_product.mp hi).1 b⟩
      · exact ⟨_, _, hY (i, q) (Finset.mem_product.mp hi).1 b⟩
    intro u f
    rw [F.sum_pair, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hi
    rw [F.add_pair, F.move_pair, F.move_pair]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, hX (i, p) hi, hY (i, q) hi,
      sign, Complex.ofReal_one, one_mul, mul_add]
    exact add_comm _ _

theorem standard_of_realized
    (h : ∀ s, ∃ F : TimeFrame A M s, F.Realizes X v) (hv : ⟪v, v⟫_ℂ = 1) :
    Standard X where
  gram i j b c := by
    have h' : Coupling 1 X X := hv ▸ coupling_of_realized (fun s => by
      obtain ⟨F, hX⟩ := h s
      exact ⟨F, hX, hX⟩)
    rw [h'.gram, mul_one]
    obtain ⟨i, p⟩ := i
    obtain ⟨j, q⟩ := j
    by_cases e : i = j
    · subst j; cases p <;> cases q <;> simp [phase]
    · simp [e]
  normal t a := by
    obtain ⟨F, hX⟩ := h (t.image Prod.fst)
    refine F.normalCombo ?_ v
      (∑ i ∈ t, (a i : ℂ) • (conj (phase i.2) • F.basis i.1)) ?_
    · intro i hi b
      exact ⟨_, _, hX i (Finset.mem_image_of_mem _ hi) b⟩
    intro u f
    rw [F.sum_pair]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hX i (Finset.mem_image_of_mem _ hi)]
    simp only [sign, Complex.ofReal_one, one_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Samples
