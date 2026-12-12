module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
public import OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.BaseChange
import OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts.Forms
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.FiberComparison
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# The de Rham bundle

Finite projective with base change, also universally.
From the log model.

Uses and adapts the existing project throughout,
in particular `OAI.NumberTheory.Transcendence.IteratedPeriods.G.Proto.Etching`
and `OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.Dry`.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

open AlgebraicGeometry CategoryTheory Cell Geo
open OAI.NumberTheory.Transcendence.PeriodRelations Marked LogCharts LogRecipe
open OAI.NumberTheory.Transcendence.IteratedPeriods LogForms OAI.NumberTheory.Transcendence.PeriodSystems FilteredComparison

variable {A B : Type} [CommRing A] [CommRing B]

open Module

lemma bc_projective {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] {t : A →+* B} {f : M → N}
    (h : IsBC t f) [Projective A M] :
    Projective B N := by
  let := t.toAlgebra
  change IsBC (algebraMap A B) f at h
  exact Projective.of_equiv h.equiv

lemma DRCoho.baseChange [Comparison]
    {X : Cell (SchFT A)} {Y : Cell (SchFT B)} {i : ℤ}
    (h : DRCoho X i) {t : A →+* B} {u : Along Y X (Sp.map t)}
    (hu : u.IsCart) : DRCoho Y i := by
  have p := h.projective
  have f := h.finite
  have b := h.bc hu
  refine drcoho b.finite (bc_projective b) ?_ ?_
  · intro C _ σ Z v hv
    refine b.of_comp (v.pullN i) ?_
    have e := (Sp.map_comp σ t).symm
    have q := h.bc (hv.comp' hu _ e)
    have eq :
        ⇑((v.comp' u _ e).pullN i) = fun x => v.pullN i (u.pullN i x) :=
      funext (u.pullN_comp v)
    rwa [eq] at q
  · intro K _ s σ Z v hv
    exact h.field s (hv.comp' hu _ (Sp.map_comp σ t).symm)

section

variable (D : Cell (SNC A))

lemma smooth_inside (j) :
    Smooth ((inside D).X j).π :=
  inferInstanceAs (Smooth (D.X j).U.π)

-- Modified from insideLinear in Etching; few lines rather than
-- pulling that additional import cone.
/-- Restricting log-model cohomology to the actual interior. -/
def restrictEquiv [Algebra ℚ A] [IsRegularRing A] (i : ℤ) :
    LH D i ≃ₗ[A] (inside D).HN i :=
  let lin : (restrict D).Linear A := D.cohAlong_linear _ LogOpen_linear
  let g : LH D i →ₗ[A] (inside D).HN i :=
    { (restrict D).H i with map_smul' := lin.H_smul }
  LinearEquiv.ofBijective g (qiso_restrict D i)

lemma restrictEquiv_apply [Algebra ℚ A] [IsRegularRing A] (i : ℤ) (x) :
    restrictEquiv D i x = restrictClass D x := by rfl

lemma drcoho_inside [Comparison] [LogFam.EvalFacts]
    [Algebra ℚ A] [IsRegularRing A] (h : FilteredBundle D)
    (i : ℤ) :
    DRCoho (inside D) i := by
  have f := h.finite i
  have p (j : ℤ) : Projective A ((inside D).HN j) := by
    have := h.projective j
    exact Projective.of_equiv (restrictEquiv D j)
  refine drcoho (Module.Finite.equiv (restrictEquiv D i)) (p i) ?_ ?_
  · intro R _ t Y u hu
    exact (Adelic.GaussManin.rbc (smooth_inside D) ⟨_, _, hu⟩).isBC i
      (.inr (fun j _ => inferInstanceAs (Module.Flat A ((inside D).HN j))))
  · intro K _ s t Y u hu
    exact Adelic.GaussManin.from_fiber (smooth_inside D) ⟨_, _, hu⟩ s i

end

variable {k : Type} [Field k]

lemma drcoho_compatible [Mixed] [LogFam.EvalFacts] [Betti.StiffGeometry]
    [Algebra k A] [Algebra.Smooth k A] (s : k →+* ℂ)
    {X : Cell (SchFT A)} (h : Compatible X) (i : ℤ) :
    DRCoho X i := by
  obtain ⟨D, ⟨e⟩⟩ := h
  have := s.charZero
  let := Algebra.compHom A (algebraMap ℚ k)
  have := IsRegularRing.of_smooth k A
  exact (drcoho_inside D (filteredBundle_of_smooth D s) i).baseChange
    ((Along.isCart_vert e.inv).cast Sp.map_id.symm)

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
