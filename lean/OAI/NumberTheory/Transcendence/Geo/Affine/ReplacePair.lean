module

public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import OAI.NumberTheory.Transcendence.Geo.Affine.Replace
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Lefschetz.AnCart

/-! # Affine replacement of a pair with injectivity on cohomology -/

open CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

private lemma rel_inj_of_section
    {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [TopologicalSpace B]
    (i : C(Y, X)) (j : C(B, A)) (f : C(A, X)) (g : C(B, Y))
    (w : f.comp j = i.comp g)
    (p : TopCart j g f i)
    (σ : C(X, A)) (e : ∀ x, f (σ x) = x)
    (R : Type) [Ring R] (n : ℤ) :
    Function.Injective (relPullH R j i f g w n) := by
  let τ := p.glue (σ.comp i) (.id Y) (fun y => e (i y))
  have h : σ.comp i = j.comp τ := ContinuousMap.ext fun y => (p.f_glue ..).symm
  refine Function.LeftInverse.injective (g := relPullH R i j σ τ h n) ?_
  have e' : f.comp σ = .id X := ContinuousMap.ext e
  have eg : g.comp τ = .id Y := ContinuousMap.ext fun y => p.g_glue ..
  intro x
  rw [relPullH_comp_apply]
  simp [e', eg]

open Limits

/-- Any closed pair has an affine replacement mapping into it with
injectivity of relative cohomology pullback on normal analytic fibers. -/
public lemma exists_affine_replacement_pair
    {S : Scheme.{0}} [IsAffine S] [IsLocallyNoetherian S]
    {X Y : SFT S} (i : Y ⟶ X) [IsClosedImmersion i.hom] :
    ∃ (A B : SFT S) (j : B ⟶ A) (f : A ⟶ X) (g : B ⟶ Y) (w : j ≫ f = g ≫ i),
      IsAffine A.X ∧ IsClosedImmersion j.hom ∧
      ∀ (s : S.pt ℂ) [NormalSpace (X.pt s)] (R : Type) [Ring R] (n : ℤ),
        Function.Injective
          (relPullH R (j.an s) (i.an s) (f.an s) (g.an s) (an_comm s w) n) := by
  obtain ⟨A, f, ha, sec⟩ := X.exists_affine_replacement
  refine ⟨A, _, pullback.fst f i, f, pullback.snd f i, pullback.condition, ha, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (pullback_hom f i).flip ‹_›
  intro s _ R _ n
  obtain ⟨σ, e⟩ := sec s ‹_›
  exact rel_inj_of_section _ _ _ _ _ (topCart_pt (pullback_hom f i) s) σ e R n

end AlgebraicGeometry.SFT
