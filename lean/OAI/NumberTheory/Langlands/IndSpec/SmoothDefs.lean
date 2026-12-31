module

public import OAI.NumberTheory.Langlands.IndSpec.CompactAPI
public import OAI.NumberTheory.Langlands.HilbRep.Vector

/-!
# Smooth sections: definitions and properties interface

Here `eval` on smooth vectors of `s.ind τ` is evaluation at 1,
and `sect` the realization as sections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IndSpec

open LieTheory.Langlands

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] [IsMatrixLie G] [IsMatrixLie M]
  (s : IndSpec G P M) (τ : HilbRep M)

/-- Predicate defining evaluation at 1. -/
def IsEval (E : (s.ind τ).Smooth →L[ℂ] τ.Smooth) : Prop :=
  ∀ v, ∃ f : s.sections τ, s.encode τ f = v.val ∧ f.val 1 = (E v).val

open Classical in
/-- Evaluation at 1: valid as such under `s.Sound`. -/
def eval : (s.ind τ).Smooth →L[ℂ] τ.Smooth :=
  if h : ∃ E, s.IsEval τ E then h.choose else 0

/-- Section of a smooth vector (as a Hilbert-valued function). -/
def sect (v : (s.ind τ).Smooth) (g : G) : τ :=
  (s.eval τ ((s.ind τ).sρ g v)).val

lemma sect_one (v : (s.ind τ).Smooth) : s.sect τ v 1 = (s.eval τ v).val := by
  rw [sect, map_one]
  rfl

lemma sect_sρ (g : G) (v : (s.ind τ).Smooth) (x : G) :
    s.sect τ ((s.ind τ).sρ g v) x = s.sect τ v (x * g) := by
  rw [sect, sect, map_mul]
  rfl

/-- Evaluation at `g` into the Hilbert space. -/
def sectAt (g : G) : (s.ind τ).Smooth →L[ℂ] τ :=
  τ.sVal.comp ((s.eval τ).comp ((s.ind τ).sρ g))

lemma sectAt_apply (g : G) (v) : s.sectAt τ g v = s.sect τ v g := rfl

/-- Compact and smooth model properties. -/
class Sound : Prop extends CompactSound s where
  isEval (τ : HilbRep M) : s.IsEval τ (s.eval τ)
  smooth_sect (τ : HilbRep M) (v) : Smooth (s.sect τ v)
  sect_dρs (τ : HilbRep M) (xs) (v) :
    s.sect τ ((s.ind τ).dρs xs v) = leftItr xs (s.sect τ v)
  exists_sect (τ : HilbRep M) (f) (h : Smooth f) (ht : s.Transforms τ f) :
    ∃ v, s.sect τ v = f
  frobenius (τ : HilbRep M) (σ : HilbRep G) (T : σ.Smooth →L[ℂ] τ)
    (h : ∀ p v, T (σ.sρ (s.emb p) v) = (s.half p : ℂ) • τ.ρ (s.proj p) (T v)) :
    ∃ L : σ.Smooth →L[ℂ] (s.ind τ).Smooth,
      (∀ g v, L (σ.sρ g v) = (s.ind τ).sρ g (L v)) ∧
      ∀ v, (s.eval τ (L v)).val = T v

export Sound (isEval smooth_sect sect_dρs exists_sect frobenius)

section Compat

variable [s.CompactSound] (h : s.IsEval τ (s.eval τ))

include h

lemma sect_of_encode_of_isEval (f : s.sections τ) (v) (e : s.encode τ f = v.val) :
    s.sect τ v = f.val := by
  funext g
  obtain ⟨f', hf', hf⟩ := h ((s.ind τ).sρ g v)
  have h' : s.shift τ g f = f' := by
    apply s.encode_injective
    rw [encode_shift, e, hf', HilbRep.val_sρ]
  rw [sect, ← hf, ← h', shift_apply, one_mul]

lemma encode_sect_of_isEval (v) :
    ∃ ht : s.sect τ v ∈ s.sections τ, s.encode τ ⟨_, ht⟩ = v.val := by
  obtain ⟨f, hf, -⟩ := h v
  rw [s.sect_of_encode_of_isEval τ h f v hf]
  exact ⟨f.property, hf⟩

end Compat

variable [s.Sound]

lemma sect_mem (v) : s.sect τ v ∈ s.sections τ :=
  (s.encode_sect_of_isEval τ (s.isEval τ) v).choose

lemma encode_sect (v) : s.encode τ ⟨_, s.sect_mem τ v⟩ = v.val :=
  (s.encode_sect_of_isEval τ (s.isEval τ) v).choose_spec

lemma sect_injective : Function.Injective (s.sect τ) := by
  intro v v' h
  apply HilbRep.Smooth.ext
  rw [← s.encode_sect τ v, ← s.encode_sect τ v']
  exact congrArg (s.encode τ) (Subtype.ext h)

lemma sect_emb (v) (p : P) (g : G) :
    s.sect τ v (s.emb p * g) = (s.half p : ℂ) • τ.ρ (s.proj p) (s.sect τ v g) :=
  (s.sect_mem τ v).2 p g

lemma eval_emb (v) (p : P) :
    s.eval τ ((s.ind τ).sρ (s.emb p) v) =
      (s.half p : ℂ) • τ.sρ (s.proj p) (s.eval τ v) := by
  have h := s.sect_emb τ v p 1
  rw [mul_one, sect_one] at h
  exact HilbRep.Smooth.ext h

open scoped InnerProductSpace in
lemma inner_smooth (v w : (s.ind τ).Smooth) :
    ⟪v.val, w.val⟫_ℂ = s.kMean (fun g => ⟪s.sect τ v g, s.sect τ w g⟫_ℂ) := by
  rw [← encode_sect, ← encode_sect]
  exact (s.compactModel τ).inner_eq _ _

end OAI.NumberTheory.Langlands.IndSpec
