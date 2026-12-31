module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Normalization

/-!
# Additional field statements and the untwisting observation

* `packet`: WD applicability for all generated labels in cor:pair-mixed.
* `given`: cor:uniform-pairs over a given field of traces, also allowing
  the traces to be specified after common twist (as the field is initially
  obtained via reduction). Output field uniform in all additional members;
  hypothesis on E need only hold per member/extension.
* `untwist`: after common twist satisfying the arithmetic bound, strengthen
  AW:thm:local(ii) to all places, further restrictions and blocks untwisted.
  In particular the given field E is a field of rationality as noted in the
  proof of cor:uniform-pairs. Agreement premise after twist. The
  decomposition before untwisting is part of prop:trace; untwisting preserves
  that direct sum on the nose and shifts weights on the summands.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

noncomputable abbrev unshift (X : FRep (QpBar p) (AbsGal F)) (t : ℤ) (w : ℕ) :=
  ((X.tate t).weightBlock w).tate (-t)

def AgreeAfter (t : ℤ) (a b : TraceMember F) : Prop :=
  (a.X.tate t).SameTrace a.ι (b.X.tate t) b.ι

structure Unshifted [PeriodRings] (b : TraceMember F) (t : ℤ)
    (E : IntermediateField ℚ (AlgClosure ℚ)) (β : ℝ) : Prop where
  geometric : b.X.Geometric
  bound : (b.X.tate t).ArithmeticBound b.ι E β
  block (w : ℕ) : (unshift b.X t w).Geometric
  weight (w : ℕ) (v : FinPlace F) : b.X.Good v →
    (unshift b.X t w).Good v ∧ (unshift b.X t w).WeightAt v (w - 2 * t)

/-- Supplementary statements on fields. -/
structure ModelSupplement [PeriodRings] [LocalWDData] : Prop where
  packet {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      (X : FRep (QpBar p) (AbsGal F)) (h : X.Geometric)
      {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) :
    ∀ {V}, (X.galRes f).withTate.TensorGenerated V → V.Geometric
  given {F : Type} [Field F] [NumberField F]
      (a : TraceMember F) (h : a.X.Geometric)
      (E : IntermediateField ℚ (AlgClosure ℚ)) (hE : FiniteDimensional ℚ E) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), E ≤ D ∧ FiniteDimensional ℚ D ∧
      ∀ b, a.Agrees b → ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K)
        (t : ℤ),
      (let X := (b.X.tate t).galRes f
       ∀ {V}, X.withTate.TensorGenerated V →
         ∀ v, X.Good v → ∃ x ∈ E, V.aFrobTrace v = b.ι x) →
      ∀ {V}, b.Label f V → ∀ v, RationalWD b.ι E (V.wd v) ∧ DefinedWD b.ι D (V.wd v)
  untwist {F : Type} [Field F] [NumberField F]
      (a : TraceMember F) (t : ℤ)
      (E : IntermediateField ℚ (AlgClosure ℚ)) (β : ℝ)
      (h : (a.X.tate t).ArithmeticBound a.ι E β) :
    AgreeAfter t a a ∧
    (∀ b, AgreeAfter t a b → Unshifted b t E β) ∧
    ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K)
      (v : FinPlace K),
    (∃ M : WD (AlgClosure ℚ) (LocalWeil v.Comp), M.Rational E ∧
      ∀ b, AgreeAfter t a b → (M.map b.ι).Iso ((b.X.galRes f).wd v)) ∧
    ∀ w : ℕ, ∃ M : WD (AlgClosure ℚ) (LocalWeil v.Comp), M.Rational E ∧
      ∀ b, AgreeAfter t a b → (M.map b.ι).Iso (((unshift b.X t w).galRes f).wd v)

end OAI.NumberTheory.Langlands.WeightMonodromy
