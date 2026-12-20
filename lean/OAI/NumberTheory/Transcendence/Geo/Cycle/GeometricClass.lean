module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Betti
public import OAI.NumberTheory.Transcendence.Geo.Point.SubCart
public import OAI.NumberTheory.Transcendence.Geo.Along.An

/-!
# Identifying integral Betti cycle classes geometrically

A corroboration: via the canonical homeomorphism of complex spaces
the cycle class agrees with that of the cycle after base change. In
particular we can take the base change to ℂ itself, so this explicitly
justifies the identification with the geometric Betti cycle class
with support, i.e., the class agreeing with the multiplicities times
the orientation classes on smooth patches in the *complex* variety.

Nothing in the definitions requires equidimensionality.
-/

@[expose] public section
noncomputable section

open TopologicalSpace CategoryTheory OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT.Cart

variable {S T : Scheme.{0}} {u : S ⟶ T} {X X' : SFT S} {Y Y' : SFT T}
  {s : S.pt ℂ} {t : T.pt ℂ}

abbrev preclosed (a : Cart u X Y) (Z : Closeds Y.X) :=
  Z.preimage a.hom.continuous

abbrev ptMap (a : Cart u X Y) (e : u.pt s = t) : C(X.pt s, Y.pt t) :=
  ⟨_,(a.ptHomeo e).continuous⟩

lemma val_ptMap (a : Cart u X Y) (e : u.pt s = t) (x : X.pt s) :
    (a.ptMap e x).val = a.hom.pt x.val := rfl

lemma Comm.ptMap {a : Cart u X Y} {b : Cart u X' Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} (h : a.Comm b f g) (e : u.pt s = t) :
    (b.ptMap e).comp (f.an s) = (g.an t).comp (a.ptMap e) := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  change b.hom.pt (f.hom.pt x.val) = g.hom.pt (a.hom.pt x.val)
  rw [← Scheme.pt.pt_comp, h.eq, Scheme.pt.pt_comp]

variable [IsLocallyNoetherian S] [IsLocallyNoetherian T]
  {Z : Closeds Y.X} {W : Closeds X.X}

abbrev complCart (a : Cart u X Y) (h : a.preclosed Z = W) :
    Cart u (X.complSub W) (Y.complSub Z) :=
  a.openSub _ _ (by subst W; rfl)

lemma comm_complImm (a : Cart u X Y) (h : a.preclosed Z = W) :
    (a.complCart h).Comm a (X.complImm W) (Y.complImm Z) :=
  a.comm_openImm _

/-- Pull on cohomology with support by the canonical homeomorphisms.
The support equation may be definitional or propositional. -/
def pullSupp {R : Type} [Ring R] (a : Cart u X Y) (e : u.pt s = t)
    (h : a.preclosed Z = W) {i : ℤ} :
    Y.suppH t R Z i →ₗ[R] X.suppH s R W i :=
  relPullH R _ _ _ _ ((a.comm_complImm h).ptMap e) i

end AlgebraicGeometry.SFT.Cart

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry AlgebraicGeometry.SFT

variable {k K : Type} [Field k] [Field K] {u : Sp K ⟶ Sp k}
  {X : SchFT K} {Y : SchFT k}

/-- Properties along any field extension, cartesian square, and compatible
complex embeddings, with Y smooth. -/
structure GeometricCycleAt (b : Cart u X Y)
    (σ : K →+* ℂ) (τ : k →+* ℂ) (e : u.pt (Sp.pt σ) = Sp.pt τ) : Prop where
  smooth : Smooth X.π
  reduced (Z : Closeds Y.X) :
    ∃ j, IsPullback (X.redImm (b.preclosed Z)).hom j b.hom (Y.redImm Z).hom
  component {Z : Closeds Y.X} {x : X.X}
      (hx : Maximal (· ∈ b.preclosed Z) x) :
      Maximal (· ∈ Z) (b.hom x) ∧ Order.coheight x = Order.coheight (b.hom x)
  codim {a : ℕ} {Z : Closeds Y.X} (hz : Y.CodimGE a Z) :
      X.CodimGE a (b.preclosed Z)
  cycles (a : ℕ) :
    ∃ F : Y.Cycles a →+ X.Cycles a,
      -- On a prime, sum of components (support base change is
      -- already reduced and of the right codimension).
      (∀ (y : Y.X) (hy : Order.coheight y = a) x,
        (Maximal (· ∈ b.preclosed (Closeds.closure {y})) x →
          (F (Cycles.prime y hy)).coeff x = 1) ∧
        (¬Maximal (· ∈ b.preclosed (Closeds.closure {y})) x →
          (F (Cycles.prime y hy)).coeff x = 0)) ∧
      ∀ (c : Y.Cycles a) {Z : Closeds Y.X}, c.support ≤ Z → Y.CodimGE a Z →
        (F c).support ≤ b.preclosed Z ∧
        b.pullSupp e rfl (c.bettiClass τ Z) = (F c).bettiClass σ (b.preclosed Z)

def GeometricCycle : Prop :=
  ∀ {k K : Type} [Field k] [Field K] {u : Sp K ⟶ Sp k}
    {X : SchFT K} {Y : SchFT k} [Smooth Y.π] (b : Cart u X Y) σ τ e,
    GeometricCycleAt b σ τ e

end OAI.NumberTheory.Transcendence
