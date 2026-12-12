module

public import OAI.NumberTheory.Transcendence.PeriodSystems.AdmissiblePeriodSystems
public import OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.Bundle
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.LogarithmicCells

/-!
# Resolution independence for logarithmic de Rham cohomology

The test compares bases, filtrations and connections after every resolution
computing cohomology on the fibers of a smooth affine chart.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison

open _root_.AlgebraicGeometry CategoryTheory Module
open PeriodRelations PeriodRelations.Marked PeriodRelations.LogCharts IteratedPeriods LogRecipe

variable {W : MarkedBase} {n : Type} {E : MarkedPairFamily W n}
  {K L : IntermediateField ℚ ℂ} {P : AffineProbe W K} {Q : AffineProbe W L}
  {A B k l : Type} [CommRing A] [CommRing B] [Field k] [Field l]
  {q : Sp A ⟶ W.model.X} {Z : Cell (SchFT A)} {X : Cell (SNC A)}

/-- An augmented cell. -/
structure Augmentation (E : MarkedPairFamily W n) (q : Sp A ⟶ W.model.X) (Z : Cell (SchFT A)) where
  a : Cell.Along Z E.cell q

namespace Augmentation

variable (T : Augmentation E q Z)

/-- Fiber of the augmentation. -/
def leg {x : A →+* k} {y : W.model.X.pt k} (e : Sp.map x ≫ q = y.hom)
    (w : E.Fiber y) (z : Fiber Z x) :=
  w.cart.vertLift (z.π.comp' T.a _ e)

lemma leg_base {x : A →+* k} {y : W.model.X.pt k} (e : Sp.map x ≫ q = y.hom)
    (w : E.Fiber y) (z : Fiber Z x) :
    Cell.bareMap (T.leg e w z) ≫ w.π.base = z.π.base ≫ T.a.base :=
  (w.cart.vertLift_base _).trans (z.π.comp'_base ..)

/-- Augmentation computes fiber cohomology in the degree of interest. -/
def Computes : Prop :=
  ∀ {k : Type} [Field k] (_ : k →+* ℂ)
    {x : A →+* k} {y : W.model.X.pt k} (e : Sp.map x ≫ q = y.hom)
    (w : E.Fiber y) (z : Fiber Z x),
    Function.Bijective (Cell.pullD E.degree (T.leg e w z))

/-- The augmentation on a pulled-back cell. -/
def along {t : A →+* B} (m : Fiber Z t) :
    Augmentation E (Sp.map t ≫ q) m.cell :=
  ⟨m.π.comp T.a⟩

/-- In particular on the interior of a pulled-back cell. -/
abbrev base (T : Augmentation E q (inside X)) (t : A →+* B) :
    Augmentation E (Sp.map t ≫ q) (inside (outer X t)) :=
  T.along (LogRecipe.fiber X t)

end Augmentation

/-- Chart factorization. -/
structure ChartFactorization (P : AffineProbe W K) (q : Sp A ⟶ W.model.X) where
  r : P.A →+* A
  eq : Sp.map r ≫ P.f = q

namespace ChartFactorization
variable (v : ChartFactorization P q)

def along (t : A →+* B) : ChartFactorization P (Sp.map t ≫ q) :=
  ⟨t.comp v.r, by rw [Sp.map_comp, Category.assoc, v.eq]⟩

def through (g : P.Hom Q) : ChartFactorization Q q :=
  ⟨v.r.comp g.r, by rw [Sp.map_comp, Category.assoc, g.over, v.eq]⟩

/-- Square of ground fields. -/
def Over [Algebra k A] (κ : K →+* k) : Prop :=
  v.r.comp (algebraMap K _) = (algebraMap k A).comp κ

lemma at_pin {x : A →+* k} {y : W.model.X.pt k} (p : P.PointOver y)
    (e : x.comp v.r = p.hom) :
    Sp.map x ≫ q = y.hom := by
  rw [← v.eq, ← Category.assoc, ← Sp.map_comp, e]
  exact congrArg Scheme.pt.hom p.point_eq

/-- The family's actual fiber bases are precisely this basis, via
the actual augmentation and restriction to the interiors. -/
def Shows (C : DeRhamChart E P) (T : Augmentation E q (inside X))
    (b : Basis n A (LH X E.degree)) : Prop :=
  ∀ {l : Type} [Field l] (s : l →+* ℂ)
    {x : A →+* l} {y : W.model.X.pt l} (p : P.PointOver y)
    (e : x.comp v.r = p.hom) (w : E.Fiber y) (z : Fiber (inside X) x) (j : n),
    Cell.pullD E.degree (T.leg (v.at_pin p e) w z) (C.basis s p w j) =
      z.evalN E.degree (restrictClass X (b j))

end ChartFactorization

variable [DecidableEq n] [Fintype n]

/-- Comparison on a smooth affine chart for a single augmentation. -/
structure ComputesFiltration (T : Augmentation E q (inside X)) (bundle : FilteredBundle X)
    (v : ChartFactorization P q) (C : DeRhamChart E P) (U : P.Frame n) : Prop where
  /-- Existence and uniqueness. -/
  frame : ∃! b, v.Shows C T b
  /-- In the given basis the pulled-back projectors realize the filtration. -/
  filtration (b) (showing : v.Shows C T b) (p : ℤ) :
    LogForms.RealizesFiltration X b p ((C.F p).map v.r)
  /-- The identification base-changes to the identification.
  Stated by persistence of the defining property, even allowing
  affine base changes not necessarily smooth (so not requiring
  uniqueness in this clause). -/
  bc {B : Type} [CommRing B] [IsRegularRing B] (t : A →+* B) :
    (T.base t).Computes ∧
      ∀ b, v.Shows C T b →
        (v.along t).Shows C (T.base t) ((bundle.bc t E.degree).basis b)
  /-- Naturality for maps of augmentations. -/
  natural {Y : Cell (SNC A)} (R : Augmentation E q (inside Y))
    (f : X ⟶ Y)
    (eq : R.a.lcomp (Cell.mapMap (SnPair.openF _) f) = T.a)
    (b c) (hb : v.Shows C T b) (hc : v.Shows C R c) (j : n) :
    (Cell.pull (Geo.Log A) f).H E.degree (c j) = b j
  /-- The identifications agree after changing frames on overlaps. -/
  transition {L : IntermediateField ℚ ℂ} {Q : AffineProbe W L}
    (g : P.Hom Q) {D : DeRhamChart E Q} {V : Q.Frame n} {G : GL n P.A}
    (e : DeRhamChart.Transition g U V C D G)
    (b c) (hb : v.Shows C T b) (hc : (v.through g).Shows D T c) :
    b.toMatrix c = G.val.map v.r

open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber KaehlerDifferential

/-- Compatibility with the Gauss–Manin connection. -/
structure HorizontalComparison (k : Type) [Field k] [Algebra k A]
    (v : ChartFactorization P q) (C : DeRhamChart E P) (U : P.Frame n) : Prop where
  filtration {X : Cell (SNC A)} (T : Augmentation E q (inside X)) (bundle : FilteredBundle X) :
    T.Computes → ComputesFiltration T bundle v C U
  /-- In any coordinates the connection on the chart pulls back to
  the logarithmic Katz connection in the specified basis. -/
  katz {J : Type} [SmallCategory J] (H : Cell J) (G : J ⥤ SNC A)
    (T : Augmentation E q (inside (H.map G))) (h : T.Computes)
    (b) (hb : v.Shows C T b)
    {ι : Type} [Fintype ι] (z : ι → A) (a : ι → Axis A)
    (axis : AxisCoordinates k _ z a)
    (c : Basis ι A Ω[A⁄k]) (dc : ∀ i, c i = D k A (z i)) :
    ∃ d : Ω[P.A⁄K] →ₛₗ[v.r] Ω[A⁄k],
      (∀ f, d (D K P.A f) = D k A (v.r f)) ∧
      ∀ i j l, b.repr (Katz.Log.op H G (a i) E.degree (b l)) j =
        c.repr (d (C.connection j l)) i

/-- Filtered base change in every degree and horizontal comparison on
each smooth affine chart for any augmentation computing fiber cohomology. -/
structure Resolution : Prop where
  bundle {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (τ : k →+* ℂ) (X : Cell (SNC A)) : FilteredBundle X
  comparison {W : MarkedBase} {n : Type} [DecidableEq n] [Fintype n]
    (E : MarkedPairFamily W n) (betti : E.HasLocalBettiBasis)
    {K : IntermediateField ℚ ℂ} {P : AffineProbe W K}
    (C : DeRhamChart E P) (U : P.Frame n) (valid : C.IsCompatible U)
    {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (τ : k →+* ℂ) {q : Sp A ⟶ W.model.X} (v : ChartFactorization P q)
    (κ : K →+* k) (sq : v.Over κ) :
    HorizontalComparison k v C U

/-- Comparison on a chart of an admissible period system. -/
theorem Resolution.chart (h : Resolution) (S : AdmissiblePeriodSystem W n)
    {U : P.Frame n} (p : S.IsFrame U)
    [Algebra k A] [Algebra.Smooth k A] (τ : k →+* ℂ)
    (v : ChartFactorization P q) (κ : K →+* k) (sq : v.Over κ) :
    HorizontalComparison k v (S.deRhamChart p) U :=
  h.comparison _ S.betti _ _ (S.deRhamChart_compatible p) τ v κ sq

end OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison
