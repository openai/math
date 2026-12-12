module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Growth
public import OAI.Analysis.BlockShear

/-!
# Exponential approximation of matrix products

Approximation at a fixed exponent and exponential closeness both persist under finite
products when the factors have nonpositive growth.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.BlockShear

namespace OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

open Leakage Presentation Matrix Filter
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι : Type} {w : ThermalScale ι} {r s : ℝ}

section
variable {A : ι → Type*} [∀ i, SeminormedAddCommGroup (A i)]
variable {a b c d : ∀ i, A i}

structure ExpApprox (w : ThermalScale ι) (a b : ∀ i, A i) (r : ℝ) : Prop where
  left : Bound w a 0
  right : Bound w b 0
  error : Bound w (fun i => a i - b i) r

def ExpClose (w : ThermalScale ι) (a b : ∀ i, A i) : Prop :=
  ∃ r < (0 : ℝ), ExpApprox w a b r

namespace ExpApprox

lemma of_error (hr : r ≤ 0) (hb : Bound w b 0)
    (h : Bound w (fun i => a i - b i) r) : ExpApprox w a b r :=
  ⟨by simpa using (h.mono hr).add hb, hb, h⟩

lemma refl (h : Bound w a 0) : ExpApprox w a a r :=
  ⟨h, h, by simp only [sub_self]; exact bound_zero w⟩

lemma symm (h : ExpApprox w a b r) : ExpApprox w b a r :=
  ⟨h.right, h.left, by simpa using h.error.neg⟩

lemma mono (h : ExpApprox w a b r) (e : r ≤ s) : ExpApprox w a b s :=
  ⟨h.left, h.right, h.error.mono e⟩

lemma trans (h : ExpApprox w a b r) (g : ExpApprox w b c r) : ExpApprox w a c r :=
  ⟨h.left, g.right, by simpa using h.error.add g.error⟩

lemma congr (h : ExpApprox w a b r)
    (e : ∀ᶠ i in w.U, a i = c i) (f : ∀ᶠ i in w.U, b i = d i) :
    ExpApprox w c d r :=
  ⟨h.left.congr e, h.right.congr f, h.error.congr <|
    (e.and f).mono fun i he => by rw [he.1, he.2]⟩

lemma traces (h : ExpApprox w a b r) (hr : r < 0) : ExpClose w a b :=
  ⟨r, hr, h⟩

end ExpApprox
namespace ExpClose

lemma of_error (hr : r < 0) (hb : Bound w b 0)
    (h : Bound w (fun i => a i - b i) r) : ExpClose w a b :=
  (ExpApprox.of_error hr.le hb h).traces hr

lemma left (h : ExpClose w a b) : Bound w a 0 := h.choose_spec.2.left

lemma right (h : ExpClose w a b) : Bound w b 0 := h.choose_spec.2.right

lemma error (h : ExpClose w a b) : ∃ r < (0 : ℝ), Bound w (fun i => a i - b i) r :=
  ⟨_, h.choose_spec.1, h.choose_spec.2.error⟩

lemma exp (h : ExpClose w a b) :
    ∃ t > (0 : ℝ), ∀ᶠ i in w.U, ‖a i - b i‖ ≤ Real.exp (-t / w.temp i) := by
  obtain ⟨r, hr, e⟩ := h.error
  obtain ⟨t, ht, ht'⟩ := exists_between hr
  exact ⟨-t, neg_pos.mpr ht', by simpa only [neg_neg] using e t ht⟩

lemma refl (h : Bound w a 0) : ExpClose w a a :=
  ⟨-1, neg_one_lt_zero, ExpApprox.refl h⟩

lemma symm (h : ExpClose w a b) : ExpClose w b a :=
  h.choose_spec.2.symm.traces h.choose_spec.1

lemma trans (h : ExpClose w a b) (g : ExpClose w b c) : ExpClose w a c := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, g⟩ := g
  exact ((h.mono (le_max_left r s)).trans (g.mono (le_max_right _ _))).traces (max_lt hr hs)

lemma congr (h : ExpClose w a b)
    (e : ∀ᶠ i in w.U, a i = c i) (f : ∀ᶠ i in w.U, b i = d i) :
    ExpClose w c d :=
  (h.choose_spec.2.congr e f).traces h.choose_spec.1

end ExpClose
end

variable {m n : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (m i)] [∀ i, DecidableEq (n i)]
  {J : Type*}

section
variable {a b c d : ∀ i, Matrix (n i) (n i) ℂ}

lemma ExpApprox.mul (h : ExpApprox w a b r) (g : ExpApprox w c d r) :
    ExpApprox w (fun i => a i * c i) (fun i => b i * d i) r := by
  refine ⟨(h.left.mmul g.left).mono (by rw [add_zero]),
    (h.right.mmul g.right).mono (by rw [add_zero]), ?_⟩
  simpa only [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel] using
    ((h.error.mmul g.left).mono (show r + 0 ≤ r by rw [add_zero])).add
      ((h.right.mmul g.error).mono (by rw [zero_add]))

lemma ExpClose.mul (h : ExpClose w a b) (g : ExpClose w c d) :
    ExpClose w (fun i => a i * c i) (fun i => b i * d i) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, g⟩ := g
  exact ((h.mono (le_max_left r s)).mul (g.mono (le_max_right _ _))).traces (max_lt hr hs)

end

section
variable {a b : J → ∀ i, Matrix (n i) (n i) ℂ}

lemma expApprox_prod (l : List J) (h : ∀ j ∈ l, ExpApprox w (a j) (b j) r) :
    ExpApprox w (fun i => (l.map fun j => a j i).prod)
      (fun i => (l.map fun j => b j i).prod) r := by
  induction l with
  | nil => exact ExpApprox.refl (bound_one w)
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h j List.mem_cons_self).mul (ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))

lemma expClose_prod (l : List J) (h : ∀ j ∈ l, ExpClose w (a j) (b j)) :
    ExpClose w (fun i => (l.map fun j => a j i).prod)
      (fun i => (l.map fun j => b j i).prod) := by
  induction l with
  | nil => exact ExpClose.refl (bound_one w)
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h j List.mem_cons_self).mul (ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))

lemma moderate_prod (l : List J) (h : ∀ j ∈ l, Moderate w (a j)) :
    Moderate w (fun i => (l.map fun j => a j i).prod) := by
  induction l with
  | nil => exact moderate_one w
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h j List.mem_cons_self).mmul (ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))

end

section Ideal

lemma bound_mode_pmat (w : ThermalScale ι) (m : ι → Type*) [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (e : ∀ i, Equiv.Perm (n i)) :
    Bound w (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ (e i).pmat ℂ) 0 :=
  ((bound_one w).kronecker (bound_pmat w e)).mono (by rw [add_zero])

variable {a : J → ∀ i, Matrix (m i × n i) (m i × n i) ℂ}

lemma expClose_prod_pmat (l : List J) {e : J → ∀ i, Equiv.Perm (n i)}
    (h : ∀ j ∈ l, ExpClose w (a j)
      (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ (e j i).pmat ℂ)) :
    ExpClose w (fun i => (l.map fun j => a j i).prod)
      (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ (l.map fun j => e j i).prod.pmat ℂ) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Equiv.pmat_one, one_kronecker_one]
    exact ExpClose.refl (bound_one w)
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.pmat_mul_perm]
    have t := (h j List.mem_cons_self).mul (ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))
    simpa only [← mul_kronecker_mul, Matrix.one_mul] using t

end Ideal

section Dilation

variable {a b : ∀ i, Matrix (m i × n i) (m i × n i) ℂ}

lemma ExpApprox.blockDilation_error (h : ExpApprox w a b r) :
    Bound w (fun i => (blockDilation (a i)).val - (blockDilation (b i)).val) r ∧
    Bound w (fun i => (blockDilation (a i))⁻¹.val - (blockDilation (b i))⁻¹.val) r := by
  have ha : Bound w (fun i => ‖a i‖) 0 :=
    h.left.of_norm_le (.of_forall fun _ => (Real.norm_of_nonneg (norm_nonneg _)).le)
  have hb : Bound w (fun i => ‖b i‖) 0 :=
    h.right.of_norm_le (.of_forall fun _ => (Real.norm_of_nonneg (norm_nonneg _)).le)
  let R i := ‖a i‖ + ‖b i‖
  have ht : Bound w (fun i => 2 + R i) 0 :=
    (bound_const w _).add (ha.add hb)
  have hK : Bound w (fun i => 3 * (2 + R i)^2) 0 := by
    simpa only [sq, add_zero] using (bound_const w 3).mul (ht.mul ht)
  have e i := blockDilation_sub (show ‖a i‖ ≤ R i from le_add_of_nonneg_right (norm_nonneg _))
    (show ‖b i‖ ≤ R i from le_add_of_nonneg_left (norm_nonneg _))
  constructor
  · refine (hK.of_norm_le_mul h.error (.of_forall fun i => ?_)).mono (by rw [zero_add])
    rw [Real.norm_of_nonneg (by positivity)]
    exact (e i).1
  · refine (hK.of_norm_le_mul h.error (.of_forall fun i => ?_)).mono (by rw [zero_add])
    rw [Real.norm_of_nonneg (by positivity)]
    exact (e i).2

lemma ExpClose.blockDilation_close {e : ∀ i, Equiv.Perm (n i)}
    (h : ExpClose w a (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ (e i).pmat ℂ))
    (he : ∀ᶠ i in w.U, e i * e i = 1) :
    ExpClose w (fun i => (blockDilation (a i)).val)
      (fun i => (1 : Matrix (Fin 2 × m i) (Fin 2 × m i) ℂ) ⊗ₖ (e i).pmat ℂ) ∧
    ExpClose w (fun i => (blockDilation (a i))⁻¹.val)
      (fun i => (1 : Matrix (Fin 2 × m i) (Fin 2 × m i) ℂ) ⊗ₖ (e i).pmat ℂ) := by
  obtain ⟨r,hr,t⟩ := h
  obtain ⟨a,b⟩ := t.blockDilation_error
  have hae : ∀ᶠ i in w.U, (e i).pmat ℂ * (e i).pmat ℂ = 1 :=
    he.mono fun i ha => by rw [← Equiv.pmat_mul_perm, ha, Equiv.pmat_one]
  constructor
  · refine ExpClose.of_error hr (bound_mode_pmat w _ e) (a.congr (hae.mono fun i h => ?_))
    rw [blockDilation_perfect _ h]
  · refine ExpClose.of_error hr (bound_mode_pmat w _ e) (b.congr (hae.mono fun i h => ?_))
    rw [blockDilation_perfect_inv _ h]

end Dilation

section Twist
variable {a a' : ∀ i, Matrix (m i × n i) (m i × n i) ℂ}
variable {e : ∀ i, Equiv.Perm (n i)}

/-- Pulling an exponential approximation back along a permutation approximates the conjugate
label permutation. -/
lemma ExpClose.pullback (t : ∀ i, Equiv.Perm (n i))
    (h : ExpClose w a (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ (e i).pmat ℂ))
    (ha : ∀ᶠ i in w.U, a' i =
        ((1 : Matrix (m i) (m i) ℂ) ⊗ₖ ((t i)⁻¹).pmat ℂ) * a i *
        ((1 : Matrix (m i) (m i) ℂ) ⊗ₖ (t i).pmat ℂ)) :
    ExpClose w a'
      (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ ((t i)⁻¹ * e i * t i).pmat ℂ) := by
  refine (((ExpClose.refl (bound_mode_pmat w m (fun i => (t i)⁻¹))).mul h).mul
    (ExpClose.refl (bound_mode_pmat w m t))).congr
      (ha.mono fun _ h' => h'.symm) (.of_forall fun i => ?_)
  rw [Equiv.pmat_mul_perm, Equiv.pmat_mul_perm,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

end Twist

end OAI.NumberTheory.Transcendence.Schanuel.PathCalibration
