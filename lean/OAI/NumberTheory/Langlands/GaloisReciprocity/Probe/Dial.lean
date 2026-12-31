module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Ground
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchScores
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchChord
public import OAI.NumberTheory.Langlands.Lines
public import OAI.NumberTheory.Langlands.GeoWeightsPurity

/-!
# Reference lines and balance on imaginary quadratic fields
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open ArithmeticGeometry.Langlands

open GlobalLanglandsGroup _root_.NumberField Grid
open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F]

lemma no_chord (h : ImagQuad F) {e : ClosureHom ℚ F} {c : fieldMask e}
    (hc : Chord c) : False := by
  obtain ⟨v,hv⟩ := hc.sun.place
  exact InfinitePlace.not_isReal_iff_isComplex.mpr (imag_complex h v) hv

lemma ne_star (h : ImagQuad F) (σ : F →+* ℂ) : ComplexEmbedding.conjugate σ ≠ σ :=
  have := h.2
  ComplexEmbedding.isReal_iff.not.mp (IsTotallyComplex.complexEmbedding_not_isReal σ)

lemma same_or_star (h : ImagQuad F) (σ τ : F →+* ℂ) :
    σ = τ ∨ ComplexEmbedding.conjugate σ = τ :=
  InfinitePlace.mk_eq_iff.mp (imag_unique h |>.elim ..)

section

variable {A : Type} [Field A]

lemma ne_of_star (h : ImagQuad F) (i : A →+* ℂ) {τ υ : F →+* A}
    (eq : ∀ x, i (υ x) = star (i (τ x))) : τ ≠ υ := by
  rintro rfl
  exact ne_star h (i.comp τ) (RingHom.ext (fun x => (eq x).symm))

lemma star_of_ne (h : ImagQuad F) (i : A →+* ℂ) {τ υ : F →+* A}
    (ne : τ ≠ υ) (x) : i (υ x) = star (i (τ x)) :=
  let b := (same_or_star h (i.comp τ) (i.comp υ)).resolve_left
    ((RingHom.cancel_left i.injective).not.mpr ne)
  DFunLike.congr_fun b.symm x


lemma color_star (h : ImagQuad F) (i : A →+* ℂ) {τ υ : F →+* A}
    (eq : ∀ x, i (υ x) = star (i (τ x))) (σ : F →+* A) :
    υ = σ ↔ τ ≠ σ := by
  constructor
  · rintro rfl
    exact ne_of_star h i eq
  · intro hn
    exact RingHom.ext fun x => i.injective ((eq x).trans (star_of_ne h i hn x).symm)

end

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : QpBar ℓ ≃+* ℂ}
  {τ : F →+* QpBar ℓ}
  {X : FRep (QpBar ℓ) (AbsGal F)}
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ F}

lemma Cool.ht_imag [WeightConjugation] (hx : Cool ι X) (h : ImagQuad F)
    {υ : F →+* QpBar ℓ} (hn : τ ≠ υ) :
    X.ht υ = mirror (X.ht τ) := by
  rw [hx.geom.weight_conjugate hx.wt ι.toRingHom (star_of_ne h _ hn)]
  simp [mirror]

lemma Cool.interval [WeightConjugation] (hx : Cool ι X) (h : ImagQuad F)
    {k : ℕ} (hf : Fits k (X.ht τ)) (υ : F →+* QpBar ℓ) : Fits k (X.ht υ) := by
  by_cases hn : τ = υ
  · exact hn ▸ hf
  rw [hx.ht_imag h hn]
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
  have := hf b hb
  unfold Has at *
  omega

/-- Geometric reference line of prescribed dial reading a. -/
structure Dial (e : ClosureHom ℚ F) (ι : QpBar ℓ ≃+* ℂ) (τ : F →+* QpBar ℓ)
    (X : FRep (QpBar ℓ) (AbsGal F)) (a : ℤ) : Prop
    extends LineMatch ι X (aut K e ι X) 0 where
  ht : X.ht τ = {a}

lemma exists_dial [SatakeAPI K] [Lines K] (h : ImagQuad F)
    (e : ClosureHom ℚ F) (ι : QpBar ℓ ≃+* ℂ)
    (τ : F →+* QpBar ℓ) (a : ℤ) : ∃ X, Dial K e ι τ X a := by
  classical
  let k υ := if υ = τ then a else -a
  have b : LabelBalanced k (-0) := by
    intro i σ υ hc
    simp only [k, color_star h i hc τ]
    by_cases hs : σ = τ <;> simp [hs]
  obtain ⟨X,P,hp,hk⟩ := Lines.of_balanced (K := K) e ι 0 b
  obtain rfl := hp.satake.aut_eq
  exact ⟨X, hp, by simp [hk, k]⟩

variable {K} {a : ℤ}

lemma Dial.cool (d : Dial K e ι τ X a) : Cool ι X :=
  ⟨d.geometric, d.hasWeight⟩

lemma Dial.arch (d : Dial K e ι τ X a) :
    (aut K e ι X).archWeights (ι.toRingHom.comp τ) = {node a} := by
  rw [d.angles, d.ht]
  simp [node]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
