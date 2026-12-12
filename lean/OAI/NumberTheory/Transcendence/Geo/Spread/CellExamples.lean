module

public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.Transcendence.Geo.Spread.Cell
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Spread

open Filter CategoryTheory AlgebraicGeometry

universe u
variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I] [BasicFacts.{u}]

omit [BasicFacts] in
lemma sft_fp {S : Scheme.{u}} [IsLocallyNoetherian S] (X : SFT S) : IsFP X.π := by
  have : LocallyOfFinitePresentation X.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  constructor

theorem cell_descends_ring (S : RingTower (WithTop I)) [S.Good]
    [IsNoetherianRing (S.obj ⊤)] (X : Cell (SchFT (S.obj ⊤)))
    (P : MorphismProperty Scheme.{u}) [Spreads P] (h : ∀ a, P (X.X a).π) :
    ∀ᶠ c : I in atTop, ∃ Y : Cell (SchFT (S.obj ↑c)),
      (∀ a, P (Y.X a).π) ∧
      Nonempty (X ≅ Y.map (SFT.baseChangeFunctor (Spec.map (S.map le_top)))) :=
  cell_descends S.spec X (fun a => sft_fp (X.X a)) P h

theorem cell_descends_alg (K : Type*) [Field K] {L : Type u} [Field L] [Algebra K L]
    (X : Cell (SchFT L)) (P : MorphismProperty Scheme.{u}) [Spreads P] (h : ∀ a, P (X.X a).π) :
    ∀ᶠ c : Finset L in atTop,
      let k := IntermediateField.adjoin K (c : Set L)
      ∃ Y : Cell (SchFT k), (∀ a, P (Y.X a).π) ∧
        Nonempty (X ≅ Y.map (SFT.baseChangeFunctor (Sp.map k.val.toRingHom))) := by
  have : IsNoetherianRing ((RingTower.alg K L).obj ⊤) := inferInstanceAs (IsNoetherianRing L)
  exact cell_descends_ring (RingTower.alg K L) X P h

omit [BasicFacts.{u}] in
theorem cell_descends_nf {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    [BasicFacts.{0}] (X : Cell (SchFT L))
    (P : MorphismProperty Scheme.{0}) [Spreads P] (h : ∀ a, P (X.X a).π) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : K →+* L) (Y : Cell (SchFT K)),
      (∀ a, P (Y.X a).π) ∧ Nonempty (X ≅ Y.map (SFT.baseChangeFunctor (Sp.map f))) := by
  obtain ⟨c, Y, hY⟩ := (cell_descends_alg ℚ X P h).exists
  let k := IntermediateField.adjoin ℚ (c : Set L)
  exact ⟨k, inferInstance, @NumberField.mk _ _ inferInstance (RingTower.finite_alg ℚ L c), k.val.toRingHom, Y, hY⟩
end OAI.NumberTheory.Transcendence.Spread
