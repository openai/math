module

public import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-!
# Approximation of good pairs: interface

If an SFT family admits a good compactification at the limit, it also
admits one at all sufficiently late finite stages. Includes spreading
out such open schemes to rings of finite type.

`SnPairSpread` is an assembly node (owner 9780). Proof plan: approximate
the compactification, boundary ideals (via closed immersions of finite
presentation), and open map. SNC is an open condition, and approximable
by descending a chart and local ideal equalities.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence.Spread

class SnPairSpread : Prop where
  eventual {I : Type} [Preorder I] [IsDirectedOrder I]
    {S : Tower (WithTop I)} [S.Good] {c : I}
    {Y : ∀ i : Scope c, SFT (S.obj i.idx)}
    (u : Unif S Y) (h : ∃ P : SnPair (S.obj ⊤), P.U = Y ⊤) :
    ∀ᶠ i in stages (Scope c), ∃ P : SnPair (S.obj i.idx), P.U = Y i

namespace SnPairSpread

variable [BasicFacts.{0}] [SnPairSpread]

lemma descends {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (S : Tower (WithTop I)) [S.Good] (P : SnPair (S.obj ⊤)) :
    ∀ᶠ i : I in atTop, ∃ P₀ : SnPair (S.obj ↑i),
      Nonempty (SFT.Cart (S.map le_top) P.U P₀.U) := by
  have fp : IsFP P.U.π := by constructor
  obtain ⟨c, l, ⟨u⟩⟩ := (spread_obj S P.U fp).exists
  refine From.start c ((eventual u ⟨P, rfl⟩).from_scope.mono fun i hci h ↦ ?_)
  obtain ⟨P₀, e⟩ := h ⊥
  change P₀.U = l.val (Scope.of i hci) at e
  refine ⟨P₀, ?_⟩
  rw [e]
  exact ⟨u.cart (show Scope.of i hci ≤ ⊤ from le_top)⟩

lemma descends_finiteType {A : Type} [CommRing A] (P : SnPair (Sp A)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra.FiniteType ℤ R)
      (σ : R →+* A) (_ : Function.Injective σ) (P₀ : SnPair (Sp R)),
      Nonempty (SFT.Cart (Sp.map σ) P.U P₀.U) := by
  obtain ⟨s, Q, h⟩ := (descends (RingTower.fg ℤ A).spec P).exists
  exact ⟨Algebra.adjoin ℤ (s : Set A), inferInstance,
    RingTower.finiteType_fg ℤ A s,
    (Algebra.adjoin ℤ (s : Set A)).val.toRingHom, Subtype.val_injective, Q, h⟩

end SnPairSpread

end OAI.NumberTheory.Transcendence.Spread
