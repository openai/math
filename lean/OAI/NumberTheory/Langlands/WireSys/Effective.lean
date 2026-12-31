module

public import OAI.NumberTheory.Langlands.WireSys.Compact
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.LabelSub

/-!
# Passing to an effective cocycle

Definitions corresponding to P2 `fc:C:effective`, `fc:dl:root`. Instead of formalizing
the no-subgroup-reduction condition here, we define "effective" to mean the conclusions
we need about roots in attained extensions. We say two cocycles are `BundleEquiv`
if splitting either is the same as splitting the other, in any such extension.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac

section
variable {C : Ac} [Tensor C] (S : WireSys C)

section
variable {G H : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  [MeasurableMul₂ G] [MeasurableInv G] [MeasurableMul₂ H] [MeasurableInv H]

/-- Splitting p is equivalent to splitting q, in any attained extension. -/
def BundleEquiv (X : C) (p : S.Label (X ⊗ₒ X) G)
    (Y : C) (q : S.Label (Y ⊗ₒ Y) H) : Prop :=
  ∀ {E : WireSys C} [E.Independent] [E.Attained] (f : S.Emb E),
    E.CanSplit X (f.label p) ↔ E.CanSplit Y (f.label q)

end

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A balanced cocycle such that adjoining a splitting has a universal property,
and the deck transformations suffice to recover the base as invariants. -/
structure Effective (X : C) (p : S.Label (X ⊗ₒ X) G) : Prop extends S.Balanced X p where
  extension {E : WireSys C} [E.Independent] [E.Attained]
      (f : S.Emb E) {u : E.Label X G}
      (hu : E.Splits X (f.label p) u)
      (hgen : (f.range ⊔ E.spanLabel u).attain = ⊤)
      {V : WireSys C} [V.Independent] [V.Attained]
      (g : S.Emb V) {v : V.Label X G}
      (hv : V.Splits X (g.label p) v) :
      ∃ h : E.Emb V, h.comp f = g ∧ h.label u = v
  invariants {E : WireSys C} [E.Independent] [E.Attained]
      (f : S.Emb E) {u : E.Label X G}
      (hu : E.Splits X (f.label p) u)
      (hgen : (f.range ⊔ E.spanLabel u).attain = ⊤)
      {Y : C} (x : E.pred Y)
      (hx : ∀ h : E.Emb E, h.comp f = f → h x = x) :
      f.range.mem x

end

universe u

/-- The reduction theorem for effective cocycles. -/
def EffectiveTheorem : Prop :=
  ∀ {C : Ac.{u}} [Tensor C] {S : WireSys C} [S.Independent] [S.Attained]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {X} {p : S.Label (X ⊗ₒ X) G},
    S.Balanced X p →
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsCompactLie H)
      (_ : MeasurableSpace H) (_ : BorelSpace H) (q : S.Label (X ⊗ₒ X) H),
      S.Effective X q ∧ S.BundleEquiv X p X q

end OAI.NumberTheory.Langlands.WireSys
