module

public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import Mathlib.Topology.SeparatedMap
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Separated implies separated

And dually, open diagonal implies local injectivity. Also pullbacks as topological pullbacks.
-/

@[expose] public section
noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {P X Y S : Scheme.{0}}

section Pullback
variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)

/-- Points of a scheme pullback as the topological pullback. -/
def _root_.CategoryTheory.IsPullback.ptHomeomorph :
    P.pt ℂ ≃ₜ Function.Pullback (f.pt : X.pt ℂ → _) g.pt :=
  h.isEmbedding_pt.toHomeomorph.trans (.setCongr h.range_pt)

theorem _root_.CategoryTheory.IsPullback.ptHomeomorph_val (z : P.pt ℂ) :
    (h.ptHomeomorph z).1 = (a.pt z, b.pt z) := rfl

variable {k : Reg}

theorem _root_.CategoryTheory.IsPullback.regAt_ptHomeomorph (z : P.pt ℂ) :
    RegAt k h.ptHomeomorph z :=
  regAt_subtype.mpr ((a.regAt_pt z).prodMk (b.regAt_pt z))

theorem _root_.CategoryTheory.IsPullback.regAt_ptHomeomorph_symm
    (w : Function.Pullback (f.pt : X.pt ℂ → _) g.pt) :
    RegAt k h.ptHomeomorph.symm w := by
  rw [h.regAt_pt_iff]
  refine (regAt_prod (h := fun p => (h.ptHomeomorph (h.ptHomeomorph.symm p)).1)).mp ?_
  exact regAt_subtype_val.congr (.of_forall fun p =>
    congrArg Subtype.val (h.ptHomeomorph.apply_symm_apply p).symm)

end Pullback

namespace Scheme.Hom

variable (f : X ⟶ Y) {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}

theorem toPullbackDiag_pt :
    toPullbackDiag (f.pt : X.pt ℂ → _) =
      (IsPullback.of_hasPullback f f).ptHomeomorph ∘ (pullback.diagonal f).pt := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, IsPullback.ptHomeomorph_val, ← pt.pt_comp,
    pullback.diagonal_fst, pullback.diagonal_snd, pt.pt_id]
  rfl

section
variable [AlgebraicGeometry.IsSeparated f]

theorem isSeparatedMap_pt : IsSeparatedMap (f.pt : X.pt ℂ → _) := by
  rw [isSeparatedMap_iff_isClosedEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isClosedEmbedding _).comp (isClosedEmbedding_pt _)

theorem isSeparatedMap_an (w : f ≫ π' = π) : IsSeparatedMap (f.an (s := s) w) :=
  fun x y e => f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x y
    (congrArg Subtype.val e)

instance t2Space_an (y : Y.pt ℂ) : T2Space (f.An y) where
  t2 x x' := f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x x'
    (x.2.trans x'.2.symm)

end

instance _root_.AlgebraicGeometry.Scheme.pt.t2Space [Scheme.IsSeparated X] :
    T2Space (X.pt ℂ) where
  t2 x x' := (terminal.from X).isSeparatedMap_pt x x' (pt.ext (Subsingleton.elim ..))

section

variable [IsOpenImmersion (pullback.diagonal f)]

theorem isLocallyInjective_pt : IsLocallyInjective (f.pt : X.pt ℂ → _) := by
  rw [IsLocallyInjective_iff_isOpenEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isOpenEmbedding _).comp (isOpenEmbedding_pt _)

theorem isLocallyInjective_an (w : f ≫ π' = π) : IsLocallyInjective (f.an (s := s) w) := by
  intro x
  obtain ⟨U,hU,hx,h⟩ := f.isLocallyInjective_pt.comp_right continuous_subtype_val
    Subtype.val_injective x
  exact ⟨U,hU,hx,fun _ hx _ hy e => h hx hy (congrArg Subtype.val e)⟩

theorem discreteTopology_an (y : Y.pt ℂ) : DiscreteTopology (f.An y) := by
  rw [discreteTopology_iff_locallyInjective y,
    ← show f.pt ∘ (@Subtype.val _ _ : f.An y → _) = _ from funext (fun x => x.2)]
  exact f.isLocallyInjective_pt.comp_right continuous_subtype_val Subtype.val_injective

end

end Scheme.Hom
end AlgebraicGeometry
