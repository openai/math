module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.AffineVanishing
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Immersions
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # Affine vanishing on Betti cohomology -/

noncomputable section

open AlgebraicGeometry Scheme CategoryTheory Topology OAI.NumberTheory.Transcendence.Analytic
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Morse

lemma analytic {X : Type} [TopologicalSpace X] [Plots X]
    {n : Type} [Fintype n]
    (f : X → n → ℂ) (he : IsClosedEmbedding f) (hf : HolImmersion f)
    (i : ℤ) (dim : ∀ x : X, ∃ d, HasDim x d ∧ (d : ℤ) < i)
    (A : Type) [AddCommGroup A] [Finite A] :
    Van A X i := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact van_empty
  | inr h =>
    have pos : 0 < i := by obtain ⟨_, -, _⟩ := dim h.some; omega
    let e : (n → ℂ) ≃L[ℂ] EuclideanSpace ℂ n := (EuclideanSpace.equiv ..).symm
    refine van (g := e ∘ f) (e.toHomeomorph.isClosedEmbedding.comp he) ?_ pos
    intro x
    obtain ⟨d, ⟨c, hx⟩, hi⟩ := dim x
    have imm := (hf _).comp (c.symm.holIsoAt (c.map_source hx)).holImmersionAt
    rw [← c.left_inv hx]
    refine patch _ c.symm.toOpenPartialHomeomorph (c.map_source hx)
      (e.contDiff.contDiffAt.comp _ imm.holAt.analyticAt.contDiffAt) ?_ (by simpa [Cn] using hi) A
    change Function.Injective (fderiv ℂ (e ∘ (f ∘ c.symm)) _)
    rw [(e.hasFDerivAt.comp _ imm.holAt.analyticAt.differentiableAt.hasFDerivAt).fderiv]
    exact e.injective.comp imm.fderiv_injective

public theorem assemblyStepBettiVanishing : EtaleRealization.BettiVanishing where
  van s X _ _ i hi A _ _ := by
    let y := Sp.pt s
    obtain ⟨n, _, j, w, _⟩ := exists_isClosedImmersion_affineSpace X.π
    let := Fintype.ofFinite n
    let a := AffineSpace.anHomeomorph n y
    have ha := HolEmbedding.ofHomeomorph a AffineSpace.regAt_anHomeomorph
      (AffineSpace.regAt_anHomeomorph_symm y)
    exact analytic (a ∘ j.an w) (a.isClosedEmbedding.comp (j.isClosedEmbedding_an w))
      (ha.comp (j.holEmbedding_an w)).holImmersion i
      (fun x => ⟨_, X.π.hasDim_an x, hi _⟩) A

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Morse
