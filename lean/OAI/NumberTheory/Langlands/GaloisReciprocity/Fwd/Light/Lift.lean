module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Clear
public import OAI.NumberTheory.Langlands.Frob
public import OAI.NumberTheory.Langlands.CompactURep
import OAI.NumberTheory.Langlands.URep.URepBasic

/-! Positive linear combinations matching almost-everywhere Frobenius. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light

open FRep Filter GlobalLanglandsGroup WeilDegree
open scoped Topology ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ ℚ}
  {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : QpBar ℓ ≃+* ℂ} {X Y : FRep (QpBar ℓ) (AbsGal ℚ)}

section formal

variable {G : Type*} [Group G] [TopologicalSpace G]

variable (G) in
abbrev Formal := UDual G →₀ ℝ

def value (f : Formal G) (z : G) : ℂ :=
  f.sum fun d a ↦ a * d.char z

theorem value_eq (f : Formal G) (z : G) {s : Finset (UDual G)} (h : f.support ⊆ s) :
    value f z = ∑ d ∈ s, f d * d.char z :=
  Finsupp.sum_of_support_subset _ h _ (by simp)

@[simp] theorem value_single (d : UDual G) (a : ℝ) (z : G) :
    value (Finsupp.single d a) z = a * d.char z :=
  Finsupp.sum_single_index (by simp)

@[simp] theorem value_zero (z : G) : value 0 z = 0 := by simp [value]

@[simp] theorem value_add (f g : Formal G) (z : G) :
    value (f + g) z = value f z + value g z :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

@[simp] theorem value_smul (a : ℝ) (f : Formal G) (z : G) :
    value (a • f) z = a * value f z := by
  rw [value_eq (a • f) _ Finsupp.support_smul, value_eq f _ (Finset.Subset.refl _), Finset.mul_sum]
  simp [mul_assoc]

theorem value_conj (f : Formal G) (x z : G) :
    value f (x * z * x⁻¹) = value f z := by
  simp [value, UDual.char, URep.char_conj]

end formal

def Fits (ι : QpBar ℓ ≃+* ℂ) (a : ℤ) (X : FRep (QpBar ℓ) (AbsGal ℚ)) (c : ZF K e → ℂ) : Prop :=
  ∀ᶠ v in cofinite, ∀ k : ℕ, c (aFrob K e v ^ k) = note ι a X v k

variable {a : ℤ} {c : ZF K e → ℂ}

lemma Fits.trace (h : Fits ι a X c) :
    ∀ᶠ v in cofinite, c (aFrob K e v) = note ι a X v 1 := by
  filter_upwards [h] with v hv using by simpa using hv 1

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light
