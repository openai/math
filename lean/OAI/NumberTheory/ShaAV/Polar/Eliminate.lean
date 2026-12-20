module

public import OAI.NumberTheory.ShaAV.Polar.Span
public import OAI.NumberTheory.ShaAV.PV.Basic
import OAI.NumberTheory.ShaAV.PV.Forms
import OAI.NumberTheory.ShaAV.Polar.Size

/-!
# Eliminating a projective bad locus

The complement of the bad locus is described by witnesses: nonvanishing
of a bounded-degree form depending polynomially on parameters. Suppose a
particular parameter avoids the bad locus completely (at every projective
point). The same holds away from a polynomial of controlled degree in the
parameters, by a Macaulay matrix.
-/

namespace SAV.Polar

open MvPolynomial Module

variable {α : Type} {D b : ℕ}

/-- Effective projective elimination via the basepoint-free spanning bound. -/
public theorem eliminate (X : PV)
    (good : (α → ℂ) → X → Prop)
    (test : ∀ a x, good a x → ∃ k ≤ D, ∃ g : (α → ℂ) → X → ℂ,
      (∀ a, g a ∈ X.forms k) ∧ (∀ y, Poly b (fun a => g a y)) ∧
      g a x ≠ 0 ∧ ∀ a y, g a y ≠ 0 → good a y)
    (a₀ : α → ℂ) (ha₀ : ∀ x, good a₀ x)
    (m : ℕ) (hm : D ≤ m)
    (span : ∀ f : X → X → ℂ, (∀ i, f i ∈ X.forms D) → (∀ x, ∃ i, f i x ≠ 0) →
      X.forms m ≤ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - D), p = q * f i}) :
    ∃ p : MvPolynomial α ℂ, eval a₀ p ≠ 0 ∧
      p.totalDegree ≤ (m + 1) ^ Fintype.card X.ι * b ∧
      ∀ a, eval a p ≠ 0 → ∀ x, good a x := by
  have witness (x : X) (d : ℕ) : ∃ s ∈ X.forms d, s x = 1 := by
    refine ⟨X.var (X.lead x) ^ d, ?_, by simp [PV.var]⟩
    simpa using X.pow_mem (X.var_mem (X.lead x)) d
  have test' (x) : ∃ f : (α → ℂ) → X → ℂ,
      (∀ a, f a ∈ X.forms D) ∧ (∀ y, Poly b (fun a => f a y)) ∧
      f a₀ x ≠ 0 ∧ ∀ a y, f a y ≠ 0 → good a y := by
    obtain ⟨k, hk, g, hg, hgp, hne, hgood⟩ := test a₀ x (ha₀ x)
    obtain ⟨s, hs, hsx⟩ := witness x (D - k)
    refine ⟨fun a => s * g a, fun a => ?_, fun y => (hgp y).const_mul _,
      mul_ne_zero (by simp [hsx]) hne,
      fun a y h => hgood a y (right_ne_zero_of_mul h)⟩
    simpa only [Nat.sub_add_cancel hk] using X.mul_mem hs (hg a)
  choose f hf hfp hne hgood using test'
  let u (a) (t : X × X.forms (m - D)) := t.2.val * f t.1 a
  have hu (a t) : u a t ∈ X.forms m := by
    simpa only [Nat.sub_add_cancel hm] using X.mul_mem t.2.property (hf t.1 a)
  have hs : X.forms m ≤ Submodule.span ℂ (Set.range (u a₀)) := by
    refine (span (fun i => f i a₀) (fun i => hf i a₀) (fun x => ⟨x, hne x⟩)).trans
      (Submodule.span_mono ?_)
    rintro _ ⟨i, q, hq, rfl⟩
    exact ⟨(i, ⟨q, hq⟩), rfl⟩
  obtain ⟨p, hp, hd, hp'⟩ := span_certificate (X.forms m) u hu
    (fun t x => (hfp t.1 x).const_mul _) a₀ hs
  refine ⟨p, hp, hd.trans (Nat.mul_le_mul_right _ (X.finrank_forms_le m)), fun a ha x => ?_⟩
  by_contra hx
  let Z : Submodule ℂ (X → ℂ) := LinearMap.ker (LinearMap.proj x)
  have hz : X.forms m ≤ Z := by
    refine (hp' a ha).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨t, rfl⟩
    have : f t.1 a x = 0 := not_ne_iff.mp (mt (hgood t.1 a x) hx)
    change u a t x = 0
    simp [u, this]
  obtain ⟨s, hs, hsx⟩ := witness x m
  exact one_ne_zero (hsx.symm.trans (hz hs))

end SAV.Polar
