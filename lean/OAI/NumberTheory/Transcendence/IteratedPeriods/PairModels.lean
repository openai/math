module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadSystem
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticDisk
public import OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts.Strata
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.PeriodSystems.PairTransport

import Mathlib.RingTheory.Etale.Field

/-!
# Realization systems on marked pair models

A pair over an embedded coefficient ring carries a de Rham frame and a
locally flat Betti basis on the universal cover. The pair model data
include the comparison, logarithmic backing, regular Hodge and weight
flags, and compatibility with its geometric fibers.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread

open AlgebraicGeometry CategoryTheory
open Groups PeriodRelations PeriodRelations.Marked PeriodSystems

/-- A marked spread is smooth over the rationals. -/
public lemma smooth_rat (W : MarkedSpread) : Algebra.Smooth ℚ W.A := by
  have : Algebra.FormallyEtale ℚ W.E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ W.E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Smooth ℚ W.E := .mk ..
  exact .comp _ W.E _

section PairModel

variable {k : Type} [Field k] {X Y : SchFT k} {f : Y ⟶ X}
variable {R R' : Type} [CommRing R] [CommRing R']

/-- Algebraic family of pairs, with specified identification with our pair
after base change along a specified point. -/
structure PairModel (f : Y ⟶ X) (p : R →+* k) where
  source : SchFT R
  target : SchFT R
  map : source ⟶ target
  closed : IsClosedImmersion map.hom
  arrow : PairMorphism (Sp.map p) f map
  cart : arrow.Cartesian

namespace PairModel

variable {p : R →+* k} {p' : R' →+* k}

abbrev cell (M : PairModel f p) : Cell (SchFT R) := Cell.pair M.map

abbrev fiber (M : PairModel f p) : Fiber M.cell p :=
  ⟨Cell.pair f, M.arrow.along,
    Cell.Along.isCart_pair _ _ _ _ _ _ _ _ M.cart.1 M.cart.2⟩

/-- The newer pair model is pulled back from the older one. -/
def Extends (M' : PairModel f p') (M : PairModel f p) : Prop :=
  ∃ (t : R →+* R') (g : PairMorphism (Sp.map t) M'.map M.map),
    p'.comp t = p ∧ g.Cartesian ∧
    M'.arrow.left ≫ g.left = M.arrow.left ∧ M'.arrow.right ≫ g.right = M.arrow.right

/-- Base-change a pair. -/
theorem exists_cartesian_pair {S T : Scheme.{0}} {X Y : SFT T}
    (f : Y ⟶ X) (hf : IsClosedImmersion f.hom) (t : S ⟶ T) :
    ∃ (X' Y' : SFT S) (f' : Y' ⟶ X') (a : PairMorphism t f' f),
      IsClosedImmersion f'.hom ∧ a.Cartesian := by
  obtain ⟨a, _, _, ha⟩ := (baseChangeCalculus (U := S)).pairBase f t
  exact ⟨_, _, _, a,
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (SFT.comm_baseChange f t).pb hf, ha⟩

theorem exists_extends (M : PairModel f p) (t : R →+* R') (p' : R' →+* k) (e : p'.comp t = p) :
    ∃ M' : PairModel f p', M'.Extends M := by
  obtain ⟨X', Y', f', g, hf', hg⟩ := exists_cartesian_pair M.map M.closed (Sp.map t)
  have E := Fiber.square _ _ e
  obtain ⟨a, hl, hr, _⟩ := baseChangeCalculus.trianglePair E g M.arrow hg
  have ha : a.Cartesian :=
    ⟨.of_right (by rw [hl, E]; exact M.cart.1) a.overLeft hg.1,
      .of_right (by rw [hr, E]; exact M.cart.2) a.overRight hg.2⟩
  exact ⟨⟨Y', X', f', hf', a, ha⟩, t, g, e, hg, hl, hr⟩

theorem Extends.trans {R'' : Type} [CommRing R''] {p'' : R'' →+* k}
    {M'' : PairModel f p''} {M' : PairModel f p'} {M : PairModel f p}
    (h' : M''.Extends M') (h : M'.Extends M) :
    M''.Extends M := by
  obtain ⟨u, a, eu, ha, la, ra⟩ := h'
  obtain ⟨t, b, et, hb, lb, rb⟩ := h
  obtain ⟨c, l, r, _⟩ := baseChangeCalculus.pairComp (Sp.map_comp u t).symm a b
  refine ⟨u.comp t, c, by rw [← RingHom.comp_assoc, eu, et], ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← l, Sp.map_comp]
    exact ha.1.paste_horiz hb.1
  · rw [← r, Sp.map_comp]
    exact ha.2.paste_horiz hb.2
  · rw [← l, ← Category.assoc, la, lb]
  · rw [← r, ← Category.assoc, ra, rb]

end PairModel

end PairModel

variable {X Y : SchFT ℂ} {f : Y ⟶ X} {i : ℤ} {n : Type} {W : MarkedSpread}

/-- A pair model on a marked spread (with its distinguished point). -/
abbrev FamilyModel (W : MarkedSpread) (f : Y ⟶ X) :=
  PairModel f W.A.val.toRingHom

/-- Two marked pair models extending the same earlier model. -/
lemma PairModel.Extends.between {X Y : SchFT ℂ} {f : Y ⟶ X}
    {R : Type} [CommRing R] {p : R →+* ℂ} {M : PairModel f p}
    {W W' : MarkedSpread} {N : W.FamilyModel f} {N' : W'.FamilyModel f}
    (h : N.Extends M) (h' : N'.Extends M) (i : W.A →+* W'.A)
    (comm : W'.A.val.toRingHom.comp i = W.A.val.toRingHom) : N'.Extends N := by
  obtain ⟨u,b,eu,hb,l,r⟩ := h
  obtain ⟨v,b',ev,hb',l',r'⟩ := h'
  have eq : i.comp u = v := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change (W'.A.val.toRingHom.comp (i.comp u)) x = (W'.A.val.toRingHom.comp v) x
    rw [← RingHom.comp_assoc, comm, eu, ev]
  have square : Sp.map i ≫ Sp.map u = Sp.map v := by rw [← Sp.map_comp, eq]
  obtain ⟨a,al,ar,-⟩ := baseChangeCalculus.trianglePair square b b' hb
  refine ⟨i,a,comm,⟨?_,?_⟩,hb.1.hom_ext ?_ ?_,hb.2.hom_ext ?_ ?_⟩
  · exact .of_right (by rw [al, square]; exact hb'.1) a.overLeft hb.1
  · exact .of_right (by rw [ar, square]; exact hb'.2) a.overRight hb.2
  · rw [Category.assoc,al,l,l']
  · rw [Category.assoc, a.overLeft, ← Category.assoc, N'.arrow.overLeft, Category.assoc,
      N.arrow.overLeft, ← Sp.map_comp, comm]
  · rw [Category.assoc,ar,r,r']
  · rw [Category.assoc, a.overRight, ← Category.assoc, N'.arrow.overRight, Category.assoc,
      N.arrow.overRight, ← Sp.map_comp, comm]

section Marking

/-- Base map to the complex points. -/
def coverPoint (W : MarkedSpread) : C(W.Cover, (Sp W.A).pt ℂ) :=
  ⟨fun t => Sp.pt (W.pointAt t).toRingHom, Sp.continuous_pt W.continuous_pointAt⟩

theorem coverPoint_eq {k : Type} [CommRing k] (s : k →+* ℂ) {p : W.A →+* k}
    {t : W.Cover} (e : s.comp p = (W.pointAt t).toRingHom) :
    (Sp.map p).pt (Sp.pt s) = W.coverPoint t := by
  rw [Sp.map_pt, Sp.toRingHom_pt, e]
  rfl

/-- A de Rham frame with logarithmic backing and a flat Betti basis
on the universal cover. -/
structure SpreadFrame (W : MarkedSpread) (Z : Cell (SchFT W.A)) (i : ℤ) (n : Type)
    [DecidableEq n] [Fintype n] where
  frame : Marked.Frame Z i n
  backing : LogCharts.Backing frame
  b (t : W.Cover) : Module.Basis n ℚ (Z.HB (W.coverPoint t) ℚ i)
  flat (T : Type) [TopologicalSpace T] [ContractibleSpace T] (a : C(T, W.Cover)) (j : n) :
    ∃ z, ∀ t, Z.evB ℚ i (W.coverPoint.comp a) t rfl z = b (a t) j

variable [DecidableEq n] [Fintype n]

/-- Evaluate at a fiber. -/
def SpreadFrame.atFiber {Z : Cell (SchFT W.A)} (F : SpreadFrame W Z i n)
    {k : Type} [Field k] (s : k →+* ℂ) {p : W.A →+* k} (x : Fiber Z p)
    (t : W.Cover) (e : s.comp p = (W.pointAt t).toRingHom) :
    x.cell.Frames s i n where
  b := (F.b t).map (x.cart.pullBEquiv ℚ i (coverPoint_eq s e))
  d := F.frame.d s x


/-- The logarithmic backing gives Betti cohomology trivializations on
contractible bases for each coefficient ring. -/
theorem SpreadFrame.stiff {Z : Cell (SchFT W.A)}
    (F : SpreadFrame W Z i n) : Z.Stiff (SFT.anOver _) (.id _) := by
  constructor
  intro R _ j T _ _ _ p u hu v e
  subst v
  have := hu.contractibleSpace
  exact F.backing.betti.good T _ (fun _ => trivial) u R j

end Marking

namespace System

variable [DecidableEq n] [Fintype n] (S : W.System n)

/-- Realization on a particular family model, with frames. -/
def Realized (r : (Cell.pair f).Frames (.id ℂ) i n) (M : W.FamilyModel f) : Prop :=
  ∃ F : SpreadFrame W M.cell i n,
    F.atFiber (.id ℂ) M.fiber W.origin (by rw [pointAt_origin]; rfl) = r ∧
    ∀ {k : Type} [Field k] (s : k →+* ℂ) {p : W.A →+* k} (x : Fiber M.cell p)
      (t : W.Cover) (e : s.comp p = (W.pointAt t).toRingHom),
      (F.atFiber s x t e).arch ⊤ = S.fiber t

/-- A first-stage spread on our pair.
Besides the realization, require horizontality. Also expose
several consequences for convenience. -/
structure IsHorizontalPairModel (f : Y ⟶ X) (r : (Cell.pair f).Frames (.id ℂ) i n) : Prop where
  realized : ∃ M, S.Realized r M
  fits : IsHorizontalOnDisks W.pointAt (fun t => (S.fiber t).P.val) S.connection
  continuous : Continuous (fun t => (S.fiber t).P.val)
  origin : S.fiber W.origin = r.arch ⊤
  mhs (t : W.Cover) : (S.fiber t).IsMHS id
  weight (t u : W.Cover) : (S.fiber t).W id = (S.fiber u).W id
  torus (h : HT) : Continuous (fun t => ((S.fiber t).T h).val)
  /-- Projectors for the de Rham Hodge filtration. -/
  flags : ∃ F : ℤ → Matrix n n W.A, (∀ p, IsIdempotentElem (F p)) ∧
    ∀ t p, (S.fiber t).dRSub ((S.fiber t).F id p) =
      LinearMap.range ((F p).map (W.pointAt t)).mulVecLin
  pair {k : Type} [Field k] (t u : W.Cover) (s s' : k →+* ℂ) (p : W.A →+* k)
      (e : s.comp p = (W.pointAt t).toRingHom) (e' : s'.comp p = (W.pointAt u).toRingHom) :
    ∃ (X' Y' : SchFT k) (g : Y' ⟶ X'), IsClosedImmersion g.hom ∧
      ∃ (z : (Cell.pair g).Frames s i n) (z' : (Cell.pair g).Frames s' i n),
        z.arch ⊤ = S.fiber t ∧ z'.arch ⊤ = S.fiber u ∧ z.d = z'.d

end System

/-- Support for a horizontal marked spread on a given model. -/
def PairModel.SpreadsWithFrames [DecidableEq n] [Fintype n] {R : Type} [CommRing R] {p : R →+* ℂ}
    (M : PairModel f p) (r : (Cell.pair f).Frames (.id ℂ) i n) (s : Set ℂ) : Prop :=
  ∀ W : MarkedSpread, s ⊆ W.A →
    (∃ M' : W.FamilyModel f, M'.Extends M) ∧
    ∀ M' : W.FamilyModel f, M'.Extends M →
      ∃ S : W.System n, S.IsHorizontalPairModel f r ∧ S.Realized r M'

/-- Pair models descend to a finitely generated ring and admit
horizontal framed realizations over sufficiently large marked spreads.
The finite support can be chosen in the original coefficient field. -/
structure PairModelDescent : Prop where
  first {X Y : SchFT ℂ} (f : Y ⟶ X) (hf : IsClosedImmersion f.hom) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (_ : Algebra.FiniteType ℚ R)
      (p : R →+* ℂ), Nonempty (PairModel f p)
  extend {X Y : SchFT ℂ} {f : Y ⟶ X}
      {R : Type} [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
      {p : R →+* ℂ} (M : PairModel f p) {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      (r : (Cell.pair f).Frames (.id ℂ) i n) :
    ∃ s : Set ℂ, s.Finite ∧ M.SpreadsWithFrames r s
  lands {k : Type} [Field k] [CharZero k] {X' Y' : SchFT k} {τ : k →+* ℂ}
      {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      (g : Y' ⟶ X') (hg : IsClosedImmersion g.hom) (z : (Cell.pair g).Frames τ i n) :
    ∃ (X Y : SchFT ℂ) (f : Y ⟶ X), IsClosedImmersion f.hom ∧
      ∃ r : (Cell.pair f).Frames (.id ℂ) i n, r.arch ⊤ = z.arch ⊤ ∧
      ∃ (R : Type) (_ : CommRing R) (p : R →+* ℂ) (M : PairModel f p) (s : Set ℂ),
        s.Finite ∧ s ⊆ Set.range τ ∧ M.SpreadsWithFrames r s

theorem PairModelDescent.exists_proto (h : PairModelDescent) [DecidableEq n] [Fintype n]
    (f : Y ⟶ X) (hf : IsClosedImmersion f.hom)
    (r : (Cell.pair f).Frames (.id ℂ) i n) :
    ∃ s : Set ℂ, s.Finite ∧ ∀ W : MarkedSpread, s ⊆ W.A →
      ∃ S : W.System n, S.IsHorizontalPairModel f r := by
  obtain ⟨_, _, _, _, _, ⟨M⟩⟩ := h.first f hf
  obtain ⟨s, hs, h⟩ := h.extend M r
  refine ⟨s, hs, fun W hW => ?_⟩
  obtain ⟨⟨M', hm⟩, h'⟩ := h W hW
  obtain ⟨S, hS, _⟩ := h' M' hm
  exact ⟨S, hS⟩

/-! ## Assembly inputs -/

/-- From frame and backing to horizontal system on that model. -/
def PairModelRealization : Prop :=
  ∀ {W : MarkedSpread} {X Y : SchFT ℂ} {f : Y ⟶ X} (M : W.FamilyModel f)
    {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (r : (Cell.pair f).Frames (.id ℂ) i n)
    (f₁ : Marked.Frame M.cell i n),
    f₁.d (.id ℂ) M.fiber = r.d → LogCharts.Backing f₁ →
    ∃ S : W.System n, S.IsHorizontalPairModel f r ∧ S.Realized r M

/-- Horizontal comparison, in given frames. -/
def HorizontalFrameComparison : Prop :=
  ∀ (W : MarkedSpread) (Z : Cell (SchFT W.A)) (i : ℤ)
    (n : Type) [DecidableEq n] [Fintype n] (F : SpreadFrame W Z i n)
    (P : W.Cover → Matrix n n ℂ),
    (∀ t (x : Fiber Z (W.pointAt t).toRingHom),
      (F.atFiber (.id ℂ) x t rfl).period.val = P t) →
    Continuous P ∧ ∃ ω, IsHorizontalOnDisks W.pointAt P ω

end OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread
