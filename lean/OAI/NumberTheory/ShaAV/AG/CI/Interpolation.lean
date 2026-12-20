module

public import OAI.NumberTheory.ShaAV.AG.CI.Theory
public import OAI.NumberTheory.ShaAV.PV.Forms

/-!
# Separators yield interpolation

Over the common zeros assume given bounded-degree separators in the strong
sense: the separator evaluates to one at its point, and its product by any
form vanishing there is in the ideal.

This implies interpolation in high degree. To control the kernel too,
suppose the separators and the original equations together generate in that
degree. (This will be a base point free application.)
-/

@[expose] public section

namespace SAV.CI

variable (X : PV) (d : ℕ) {ι : Type*} (f : ι → X → ℂ)

/-- Where the equations should span the kernel, via multiples. -/
def multiples (m : ℕ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d), p = q * f i}

lemma multiples_vanish {m : ℕ} {g : X → ℂ} (hg : g ∈ multiples X d f m)
    (x : X) (hx : x ∈ zeros f) : g x = 0 := by
  induction hg using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i,q,-,rfl⟩ := h
    rw [Pi.mul_apply, hx i, mul_zero]
  | zero => rfl
  | add _ _ _ _ a b => rw [Pi.add_apply, a, b, add_zero]
  | smul _ _ _ a => rw [Pi.smul_apply, a, smul_zero]

structure Separators (e : ℕ) where
  b : zeros f → X → ℂ
  mem (x) : b x ∈ X.forms e
  value (x) : b x x = 1
  annihilate (x : zeros f) {n g} : g ∈ X.forms n → g x = 0 → g * b x ∈ multiples X d f (n + e)

namespace Separators

variable {X d f} {e : ℕ} (s : Separators X d f e)

lemma off {x y : zeros f} (hne : x ≠ y) : s.b x y = 0 := by
  by_contra hy
  refine hne (Subtype.ext (X.ext fun i j => ?_))
  let g := X.coord x i • X.var j - X.coord x j • X.var i
  have hg : g ∈ X.forms 1 :=
    sub_mem (Submodule.smul_mem _ _ (X.var_mem _)) (Submodule.smul_mem _ _ (X.var_mem _))
  have he (z) : g z = 0 ↔ X.coord x i * X.coord z j = X.coord x j * X.coord z i :=
    sub_eq_zero
  have hz := multiples_vanish X d f (s.annihilate x hg ((he _).mpr (mul_comm ..))) y y.property
  exact (he _).mp ((mul_eq_zero.mp hz).resolve_right hy)

include s in
lemma finite : (zeros f).Finite := by
  have h : LinearIndependent ℂ (fun x => (⟨s.b x, s.mem x⟩ : X.forms e)) := by
    refine linearIndependent_iff'.mpr fun t c hc x hx => ?_
    replace hc := congrArg (X.forms e).subtype hc
    simp only [map_sum, map_smul, map_zero, Submodule.coe_subtype] at hc
    replace hc := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hc
    rw [Finset.sum_eq_single_of_mem x hx, s.value, mul_one] at hc
    · exact hc
    · exact fun y _ hne => mul_eq_zero_of_right _ (s.off hne)
  exact h.finite

include s in
lemma surj {m : ℕ} (hm : e ≤ m) (a : zeros f → ℂ) :
    ∃ g ∈ X.forms m, ∀ x : zeros f, g x = a x := by
  letI := s.finite.fintype
  refine ⟨∑ x, a x • (X.var (X.lead x) ^ (m-e) * s.b x), sum_mem (fun x _ => ?_), fun x => ?_⟩
  · refine Submodule.smul_mem _ _ ?_
    simpa only [one_mul, Nat.sub_add_cancel hm] using
      X.mul_mem (X.pow_mem (X.var_mem (X.lead x)) (m-e)) (s.mem x)
  · rw [Finset.sum_apply, Finset.sum_eq_single x]
    · simp [PV.var, s.value]
    · intro y _ hne
      simp [s.off hne]
    · simp

lemma free (x : X) : ∃ i, Sum.elim f s.b i x ≠ 0 := by
  by_cases hx : x ∈ zeros f
  · exact ⟨.inr ⟨x,hx⟩, (s.value ⟨x,hx⟩).trans_ne one_ne_zero⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    exact ⟨.inl i, hi⟩

/-- Interpolation follows if augmenting the equations by separators gives
generation. -/
lemma interp {m : ℕ} (hm : e ≤ m)
    (h : X.forms m ≤ Submodule.span ℂ
      {p | ∃ i, ∃ q ∈ X.forms (m - Sum.elim (fun _ => d) (fun _ => e) i),
        p = q * Sum.elim f s.b i}) :
    Interp X d f m := by
  refine ⟨s.finite, s.surj hm, fun {g} hg hv => ?_⟩
  letI := s.finite.fintype
  let L (x : zeros f) := X.var (X.lead x) ^ (m-e)
  suffices g - ∑ x : zeros f, g x • (L x * s.b x) ∈ multiples X d f m by
    simpa [multiples, show ∀ x : zeros f, g x = 0 from fun x => hv x x.property] using this
  replace hg := h hg
  clear hv
  induction hg using Submodule.span_induction with
  | zero => simp
  | add g k _ _ a b =>
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
    exact add_mem a b
  | smul c g _ a =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← smul_sub]
    exact Submodule.smul_mem _ _ a
  | mem p hp =>
    obtain ⟨i,q,hq,rfl⟩ := hp
    cases i with
    | inl i =>
      simp [show ∀ x : zeros f, f i x = 0 from fun x => x.property i]
      exact Submodule.subset_span ⟨i, q, hq, rfl⟩
    | inr x =>
      rw [Sum.elim_inr] at hq
      simp only [Sum.elim_inr, Pi.mul_apply]
      rw [Finset.sum_eq_single x]
      · rw [s.value, mul_one, ← smul_mul_assoc, ← sub_mul]
        have hL : L x ∈ X.forms (m-e) := by
          simpa using X.pow_mem (X.var_mem (X.lead x)) (m-e)
        have hh := sub_mem hq (Submodule.smul_mem _ (q x) hL)
        have ha := s.annihilate x hh (by simp [L, PV.var])
        rwa [Nat.sub_add_cancel hm] at ha
      · intro y _ hne
        simp [s.off (Ne.symm hne)]
      · simp

end Separators
end SAV.CI
