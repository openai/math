module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Spacing

/-!
# Upper limit estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


/-- A majorant with given limit. -/
def Ceiling (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, f ≤ᶠ[fog] g ∧ Tendsto g fog (𝓝 a)

namespace Ceiling

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma of_tendsto (h : Tendsto f fog (𝓝 a)) : Ceiling f a :=
  ⟨_,.refl ..,h⟩

lemma mono (h : Ceiling g a) (hle : f ≤ᶠ[fog] g) : Ceiling f a := by
  obtain ⟨u,hu,ht⟩ := h
  exact ⟨_,hle.trans hu,ht⟩

lemma mono' (h : Ceiling g a) (hle : ∀ t, f t ≤ g t) : Ceiling f a :=
  h.mono (Eventually.of_forall hle)

lemma const (a) : Ceiling (fun _ => a) a := of_tendsto tendsto_const_nhds

lemma add (hf : Ceiling f a) (hg : Ceiling g b) :
    Ceiling (fun t => f t + g t) (a+b) := by
  obtain ⟨u,hu,ht⟩ := hf
  obtain ⟨v,hv,ht'⟩ := hg
  exact ⟨_,(hu.and hv).mono fun _ h => add_le_add h.1 h.2, ht.add ht'⟩

lemma widen (hf : Ceiling f a) (h : a ≤ b) : Ceiling f b := by
  have hh := hf.add (const (b-a))
  rw [add_sub_cancel] at hh
  exact hh.mono' fun _ => le_add_of_nonneg_right (by linarith)

lemma mul_const_left (hf : Ceiling f a) {c} (hc : 0 ≤ c) :
    Ceiling (fun t => c * f t) (c*a) := by
  obtain ⟨u,hu,ht⟩ := hf
  exact ⟨_,hu.mono fun _ h => mul_le_mul_of_nonneg_left h hc, tendsto_const_nhds.mul ht⟩

lemma mul (hf : Ceiling f a) (hg : Ceiling g b) (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) :
    Ceiling (fun t => f t * g t) (a*b) := by
  obtain ⟨u,hu,ht⟩ := hf
  obtain ⟨v,hv,ht'⟩ := hg
  exact ⟨_,(hu.and hv).mono fun _ h =>
    mul_le_mul h.1 h.2 (hg0 _) ((hf0 _).trans h.1), ht.mul ht'⟩

lemma le (hf : Ceiling f a) (h : ∀ᶠ t in fog, b ≤ f t) : b ≤ a := by
  obtain ⟨u,hu,ht⟩ := hf
  exact ge_of_tendsto ht ((h.and hu).mono fun _ h => h.1.trans h.2)

end Ceiling

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
