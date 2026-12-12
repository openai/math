module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValCoherence
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Centers
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pull
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat

/-!
# A continuity statement for cells over valuation sites

Suppose given

* a diagram X of qcqs scheme pairs over an affine base A;
* coefficients E on their valuation sites, bounded below;
* a class ξ in the cohomology of E on a finite cell.

Suppose ξ dies when restricting over B (another affine base). Then it
already dies over an affine chart over A to which B lifts.

For application to integral period evaluations in paper 1.

We give the statement as `ValCellDescent`. The property restricting to
zero is `KilledOver`; it may be checked on one cartesian square. See
`KilledOver.of_cartesian`, `KilledOver.zero`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open CategoryTheory

universe u v w

variable {J : Type u} [Category.{v} J] {X Y T : J ⥤ PairScheme}
variable {A B : PairScheme}
variable {E : Coeffs (valSites.pre X)}

/-- ξ restricts to zero above B. Using a universal test avoids any
dependence on choices of pullback diagrams. -/
def KilledOver (x : X ⟶ (Functor.const J).obj A) {c : Cell J} {i : ℤ}
    (ξ : (c.coh E.Rsections).H i) (a : B ⟶ A) : Prop :=
  ∀ {T : J ⥤ PairScheme} (g : T ⟶ X) (t : T ⟶ (Functor.const J).obj B)
    (_ : ∀ j, g.app j ≫ x.app j = t.app j ≫ a),
    (c.cohNat ((valSites.preMap g).pullArrow E).rg).H i ξ = 0

namespace KilledOver

variable {x : X ⟶ (Functor.const J).obj A} {c : Cell J} {i : ℤ}
  {ξ : (c.coh E.Rsections).H i} {a : B ⟶ A}

theorem zero (h : KilledOver x ξ a)
    (g : T ⟶ X) (t : T ⟶ (Functor.const J).obj B)
    (sq : ∀ j, g.app j ≫ x.app j = t.app j ≫ a)
    {D : Coeffs (valSites.pre T)} (v : E.Arrow D) (hv : v.base = valSites.preMap g) :
    (c.cohNat v.rg).H i ξ = 0 := by
  rw [← ((valSites.preMap g).isPull_pullArrow E).descend_comp v hv,
    Coeffs.Arrow.rg_comp, Cell.cohNat_comp, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply, h g t sq, map_zero]

theorem of_cartesian
    (f : Y ⟶ X) (y : Y ⟶ (Functor.const J).obj B)
    (pb : ∀ j, IsPullback (f.app j) (y.app j) (x.app j) a)
    {D : Coeffs (valSites.pre Y)} (u : E.Arrow D)
    (hu : u.base = valSites.preMap f) (hp : u.IsPull)
    (hz : (c.cohNat u.rg).H i ξ = 0) :
    KilledOver x ξ a := by
  intro T g t sq
  have h : IsPullback f y x ((Functor.const J).map a) :=
    .of_forall_isPullback_app pb
  obtain ⟨e, rfl, _⟩ := h.exists_lift g t (NatTrans.ext (funext sq))
  rw [← hp.factor_comp ((valSites.preMap (e ≫ f)).pullArrow E)
      (valSites.preMap e) (by rw [hu]; exact valSites.preMap_comp _ _),
    Coeffs.Arrow.rg_comp, Cell.cohNat_comp, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply, hz, map_zero]

lemma cartesian_iff
    (f : Y ⟶ X) (y : Y ⟶ (Functor.const J).obj B)
    (pb : ∀ j, IsPullback (f.app j) (y.app j) (x.app j) a)
    {D : Coeffs (valSites.pre Y)} (u : E.Arrow D)
    (hu : u.base = valSites.preMap f) (hp : u.IsPull) :
    KilledOver x ξ a ↔ (c.cohNat u.rg).H i ξ = 0 :=
  ⟨fun h => h.zero f y (fun j => (pb j).w) u hu, of_cartesian f y pb u hu hp⟩

lemma precomp (h : KilledOver x ξ a) {P : PairScheme} (g : P ⟶ B) :
    KilledOver x ξ (g ≫ a) := by
  intro T f t sq
  apply h f (t ≫ (Functor.const J).map g)
  intro j
  exact (sq j).trans (Category.assoc _ _ _).symm

end KilledOver

/-- Descent of vanishing of a class to an affine valuation chart.
Universes: index category objects, morphisms; coefficient stalks. -/
class ValCellDescent : Prop where
  descends
    {J : Type u} [Category.{v} J]
    {A B : PairScheme} {X : J ⥤ PairScheme} {x : X ⟶ (Functor.const J).obj A}
    {E : Coeffs.{1,w} (valSites.pre X)}
    {c : Cell J} {i : ℤ} {ξ : (c.coh E.Rsections).H i} {a : B ⟶ A}
    (ha : PairAffine A) (hb : PairAffine B) (hx : ∀ j, PairQCQS (X.obj j))
    (bd : ∀ j, (E.obj j).BoundedBelow)
    (h : KilledOver x ξ a) :
    ∃ (P : PairScheme) (p : P ⟶ A) (b : B ⟶ P),
      PairAffine P ∧ pairFP p ∧ b ≫ p = a ∧ KilledOver x ξ p

end OAI.NumberTheory.Transcendence.Deep
