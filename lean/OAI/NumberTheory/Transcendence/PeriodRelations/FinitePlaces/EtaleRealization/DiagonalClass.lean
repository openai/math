module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ClosedSupport
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Hirsch
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Hypercohomology
public import OAI.NumberTheory.Transcendence.Deep.Et.CupMore
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# A diagonal class as a natural transformation

Let `P` be proper over an algebraically closed field, write `x y` for
the two projections on `P × P`, and fix an étale cocycle `δ` supported
on the diagonal, degree `m`, coefficients `ℤ/ℓ`. Given a bounded below
complex `E` of sheaves on `P` killed by ℓ, we construct a natural roof

    E[-m] → Rx_* y^*E ← const(RΓ(E)).

Left map: use δ and its support to turn from the second projection
to the first; then use adjunction. Right map: proper base change,
a quasi-isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD

open CategoryTheory AlgebraicGeometry CxSh
open Function (Injective Surjective Bijective)
open EtSite (map)

universe u v
variable {P Z : Scheme.{0}}

/-! ## Turning one projection into the other -/

namespace Turn

section
variable {S : Site} {T : Site} {d : Geom S T} {x y : Geom T S}
    (hx : x.comp d = .id S) (hy : y.comp d = .id S)

@[implicit_reducible]
def toPush (hx : x.comp d = .id S) (A : CxSh S) : A.Arrow (d.pushCx A) :=
  d.intoPush x (.id A) hx.symm

lemma counit_toPush (A : CxSh S) :
    (d.counitCx A).comp (toPush hx A) = .id A := d.counit_intoPush ..

lemma toPush_nat {A : CxSh S} {B : CxSh S} (f : A.Hom B) :
    (toPush hx B).comp f.arrow = (f.push d).arrow.comp (toPush hx A) := by
  apply d.intoPush_ext
  · exact (Geom.id_comp x).trans (Geom.comp_id x).symm
  · rw [← Arrow.comp_assoc, counit_toPush,
        ← Arrow.comp_assoc (d.counitCx B), f.counit_push, Arrow.comp_assoc, counit_toPush]
    simp

lemma toPush_global (A : CxSh S) : (toPush hx A).global = (toPush hy A).global := by
  have W : (d.counitCx A).global.comp (toPush hx A).global =
      (d.counitCx A).global.comp (toPush hy A).global := by
    rw [← Arrow.global_comp, ← Arrow.global_comp, counit_toPush, counit_toPush]
  exact Cx.Hom.ext fun i z => (d.pushGlobalCx_bijective A i).1 (Cx.Hom.congr_f W z)

end

variable {d : P ⟶ Z} {x y : Geom (EtSite Z) (EtSite P)}
variable (hy : y.comp (map d) = .id _) (A : CxSh.{_,u} (EtSite P))

section
variable [IsClosedImmersion d] [EtIntegralBC.{u}]

lemma bijective (p : Z.GeomPt) (hp : p.center ∈ Set.range d) (i) :
    Bijective (((toPush hy A).app p).f i) := by
  obtain ⟨q,rfl⟩ : ∃ q : P.GeomPt, q.push d = p := by
    obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced p.hom d (by
      rintro _ ⟨s,rfl⟩; rwa [Subsingleton.elim s default])
    exact ⟨_, (⟨g,hg⟩ : p.Lift d).push_up⟩
  have hi : (((map d).counitCx _).comp (toPush hy A)).IsPull := by
    rw [counit_toPush]
    exact fun _ _ => Function.bijective_id
  exact ((EtIntegralBC.counit_closed d _ q i).of_comp_iff' _).mp (hi q i)

lemma surjective (p : Z.GeomPt) (i) : Surjective (((toPush hy A).app p).f i) := by
  by_cases hp : p.center ∈ Set.range d
  · exact (bijective hy A p hp i).2
  · exact fun z => ⟨0,(EtIntegralBC.outside d A hp i).elim ..⟩

variable {A}

lemma factor {B : CxSh (EtSite Z)} (u : A.Arrow B) (b : u.base = y)
    (hu : ∀ p : Z.GeomPt, p.center ∉ Set.range d → u.app p = 0) :
    ∃ f : ((map d).pushCx A).Hom B, f.arrow.comp (toPush hy A) = u := by
  subst y
  have (p : Z.GeomPt) : ∃ g : (((map d).pushCx A).stalk p ⟶ₖ B.stalk p),
      g.comp ((toPush hy A).app p) = u.app p := by
    by_cases hp : p.center ∈ Set.range d
    · refine ⟨(u.app p).comp (Cx.Hom.inverse _ (bijective hy A p hp)), ?_⟩
      ext; simp
    · exact ⟨0, by rw [Cx.Hom.zero_comp, hu p hp]⟩
  choose g w using this
  refine ⟨⟨g, ?_⟩, Arrow.ext (Geom.comp_id u.base) (fun p => heq_of_eq (w p))⟩
  intro i
  refine Sheets.Map.of_surjective ((toPush hy A).map i) (fun p => surjective hy A p i) ?_
  have a := u.map i; simp only [← w] at a; exact a

lemma cancel {B : CxSh (EtSite Z)}
    {f g : ((map d).pushCx A).Hom B}
    (e : f.arrow.comp (toPush hy A) = g.arrow.comp (toPush hy A)) : f = g := by
  ext p i z
  obtain ⟨a,rfl⟩ := surjective hy A p i z
  exact Cx.Hom.congr_f (eq_of_heq (Arrow.congr_heq_app e p)) a

end

variable (hx : x.comp (map d) = .id _) {A} {B : CxSh (EtSite Z)}

/-- An arrow turned from the second to the first projection. -/
def Related (u v : A.Arrow B) : Prop :=
  ∃ f : ((map d).pushCx A).Hom B,
    u = f.arrow.comp (toPush hy A) ∧ v = f.arrow.comp (toPush hx A)

variable {hx hy}

lemma Related.global {u v : A.Arrow B} (t : Related hy hx u v) :
    v.global = u.global := by
  obtain ⟨_,rfl,rfl⟩ := t
  rw [Arrow.global_comp, Arrow.global_comp, toPush_global hx hy]

variable [IsClosedImmersion d] [EtIntegralBC.{u}]

lemma exists_related (hy : y.comp (map d) = .id _) (hx : x.comp (map d) = .id _)
    (u : A.Arrow B) (b : u.base = y)
    (hu : ∀ p : Z.GeomPt, p.center ∉ Set.range d → u.app p = 0) :
    ∃ v : A.Arrow B, v.base = x ∧ Related hy hx u v := by
  obtain ⟨f,rfl⟩ := factor hy u b hu
  exact ⟨_, Geom.comp_id x, f, rfl, rfl⟩

lemma Related.nat {u v : A.Arrow B} (t : Related hy hx u v)
    {A' : CxSh (EtSite P)} {B' : CxSh (EtSite Z)}
    {u' v' : A'.Arrow B'} (t' : Related hy hx u' v')
    {a : A.Hom A'} {b : B.Hom B'}
    (e : u'.comp a.arrow = b.arrow.comp u) :
    v'.comp a.arrow = b.arrow.comp v := by
  obtain ⟨f,rfl,rfl⟩ := t
  obtain ⟨g,rfl,rfl⟩ := t'
  rw [Arrow.comp_assoc, toPush_nat,
    ← Arrow.comp_assoc, ← Hom.comp_arrow, ← Arrow.comp_assoc b.arrow, ← Hom.comp_arrow] at e ⊢
  rw [cancel hy e]

end Turn

/-! ## Acting by a fixed class -/

section
variable {m : ℤ} {S : Site} {A : CxSh S} {B : CxSh S} {C : CxSh S}
    (p : Pairing A B C) {x : A.globalCx.E m} (hx : A.globalCx.Cycle x)

/-- Cup with a fixed cycle. -/
def act (p : Pairing A B C) {x : A.globalCx.E m} (hx : A.globalCx.Cycle x) :
    (B.shift (-m)).Hom C where
  app q := {
    f i := ((p.app q).f (by omega : m + (i + -m) = i) ((A.globalEval q).f _ x)).comp Cx.shift.val
    comm {i j} h z := by
      rw [AddMonoidHom.comp_apply,
        Cx.Pairing.leibniz _ _ rfl (by omega : i + -m + 1 = j + -m),
        (Cx.cycle_iff rfl _).mp (hx.map _)]
      rw [AddMonoidHom.comp_apply]
      change _ = ((p.app q).f _ _) (Cx.shift.val (((B.stalk q).shift (-m)).d h z))
      rw [Cx.shift.val_d]
      simp
  }
  map i U s hs := p.map (by omega : m + (i + -m) = i)
    (A.map_sectionEval x (Sheets.global_const S () U)) hs

lemma act_nat {B' : CxSh S} {C' : CxSh S}
    {p : Pairing A B C} {q : Pairing A B' C'} {f : B.Hom B'} {g : C.Hom C'}
    (h : p.Maps q (.id _) f g) :
    (act q hx).comp (f.shift (-m)) = g.comp (act p hx) := by
  ext s i y
  exact (h s (by omega : m + (i + -m) = i)
    ((A.globalEval s).f _ x) (Cx.shift.val y)).symm

lemma act_zero (s : S.pt) (e : (A.globalEval s).f _ x = 0) :
    (act p hx).app s = 0 := by
  ext i y
  change ((p.app s).f _ ((A.globalEval s).f _ x)) (Cx.shift.val y) = 0
  rw [e]; simp

lemma act_shift_x {l : ℕ} {T : Site} {D : CxSh T} {i j : ℤ}
    (g : Generator l (Sh.const T Unit) D j) (a : D.Arrow B)
    (e : i + -m = j) :
    ((act p hx).arrow.comp (a.shift (-m))).global.f i (g.shift e).x =
      p.global.f (by omega) x (a.global.f j g.x) := by
  subst j; rfl

end

/-! ## Setup -/

structure Diag (l : ℕ) (m : ℤ) (P : Scheme.{0}) where
  S : Scheme.{0}
  f : P ⟶ S
  proper : IsProper f
  center (p : (EtSite S).pt) : (EtSite S).IsCenter p
  Z : Scheme.{0}
  x : Z ⟶ P
  y : Z ⟶ P
  sq : IsPullback y x f f
  d : P ⟶ Z
  closed : IsClosedImmersion d
  dx : d ≫ x = 𝟙 P
  dy : d ≫ y = 𝟙 P
  z : (Et.cochain (ZMod l) Z).E m
  cycle : (Et.cochain (ZMod l) Z).Cycle z
  supported : CxSh.Supported (Set.range d) z

attribute [instance] Diag.proper Diag.closed

variable {l : ℕ} {m : ℤ}

namespace Diag
variable (D : Diag l m P)

def δ : Et.cohom (ZMod l) D.Z m := (Et.cochain _ _).cl D.z

lemma hx : (map D.x).comp (map D.d) = .id _ := by
  rw [← EtSite.map_comp, D.dx, EtSite.map_id]

lemma hy : (map D.y).comp (map D.d) = .id _ := by
  rw [← EtSite.map_comp, D.dy, EtSite.map_id]

/-- Choose pullback on coefficients. -/
structure Choice (A : CxSh.{_,u} (EtSite P)) where
  good : Good l A
  B : CxSh.{_,u} (EtSite D.Z)
  goodB : Good l B
  a : A.Arrow B
  base : a.base = map D.y
  pull : a.IsPull

variable {A : CxSh.{_,u} (EtSite P)} {A' : CxSh.{_,v} (EtSite P)}

def standard (hA : Good l A) : D.Choice A where
  good := hA
  B := (map D.y).pullCx A
  goodB := ⟨hA.kill.pull _, hA.bdd.imp (fun _ h _ => h _)⟩
  a := (map D.y).pullCxArrow A
  base := rfl
  pull := (map D.y).isPull_pullCxArrow A

variable {D}

namespace Choice

variable (c : D.Choice A) (c' : D.Choice A')

lemma over (f : A.Hom A') :
    ∃ g : c.B.Hom c'.B, c'.a.comp f.arrow = g.arrow.comp c.a := by
  refine ⟨(c.pull.factor (c'.a.comp f.arrow) (.id _) ?_).vertical rfl, ?_⟩
  · rw [Geom.comp_id, Arrow.comp_base, c.base, c'.base]; exact (Geom.id_comp _)
  · rw [Arrow.arrow_vertical, Arrow.IsPull.factor_comp]

def pair : Pairing (Et.coeff (ZMod l) D.Z) c.B c.B :=
  letI := c.goodB.kill.scalar
  scalarPair (ZMod l) c.B

def u : (A.shift (-m)).Arrow c.B.god :=
  (act c.pair.god D.cycle).arrow.comp ((c.B.augment.arrow.comp c.a).shift (-m))

lemma base_u : c.u.base = map D.y := by
  change (c.a.base.comp (.id _)).comp (.id _) = _
  rw [Geom.comp_id, Geom.comp_id, c.base]

lemma zero_u (p : D.Z.GeomPt) (hp : p.center ∉ Set.range D.d) : c.u.app p = 0 := by
  rw [u, Arrow.comp_app]
  rw [show (act c.pair.god D.cycle).arrow.app p = 0 from
    act_zero c.pair.god D.cycle p (D.supported p hp), Cx.Hom.zero_comp]
  rfl

lemma u_nat {f : A.Hom A'} {g : c.B.Hom c'.B}
    (e : c'.a.comp f.arrow = g.arrow.comp c.a) :
    c'.u.comp (f.shift (-m)).arrow = g.god.arrow.comp c.u := by
  have h : c.pair.Maps c'.pair (.id _) g g :=
    letI := c.goodB.kill.scalar
    letI := c'.goodB.kill.scalar
    g.linear_zmod.maps_scalarPair
  have h' := h.god
  rw [Hom.god_id] at h'
  rw [u, u, Arrow.comp_assoc, show (f.shift (-m)).arrow = f.arrow.shift (-m) from rfl,
    ← Arrow.shift_comp, Arrow.comp_assoc, e, ← Arrow.comp_assoc c'.B.augment.arrow,
    ← Hom.comp_arrow, Hom.augment, Hom.comp_arrow, Arrow.comp_assoc, Arrow.shift_comp,
    ← Arrow.comp_assoc, show g.god.arrow.shift (-m) = (g.god.shift (-m)).arrow from rfl,
    ← Hom.comp_arrow, act_nat D.cycle h', Hom.comp_arrow, Arrow.comp_assoc]

section
variable [EtIntegralBC.{u}]

lemma exists_v : ∃ v : (A.shift (-m)).Arrow c.B.god, v.base = map D.x ∧
    Turn.Related D.hy D.hx c.u v :=
  Turn.exists_related D.hy D.hx c.u c.base_u c.zero_u

def eta : (A.shift (-m)).Hom ((map D.x).Rpush c.B) :=
  (map D.x).adjoint _ c.exists_v.choose_spec.1

lemma eta_turn : Turn.Related D.hy D.hx c.u
    (((map D.x).Rcounit c.B).comp c.eta.arrow) := by
  rw [eta, Geom.Rcounit, Geom.counit_adjoint]
  exact c.exists_v.choose_spec.2

lemma eta_nat [EtIntegralBC.{v}] {f : A.Hom A'} {g : c.B.Hom c'.B}
    (e : c'.a.comp f.arrow = g.arrow.comp c.a) :
    c'.eta.comp (f.shift (-m)) = (g.Rpush (map D.x)).comp c.eta := by
  apply Hom.arrow_injective
  suffices ∀ h i : (A.shift (-m)).Hom ((map D.x).Rpush c'.B),
      ((map D.x).Rcounit c'.B).comp h.arrow = ((map D.x).Rcounit c'.B).comp i.arrow →
      h.arrow = i.arrow by
    apply this
    rw [Hom.comp_arrow, Hom.comp_arrow, ← Arrow.comp_assoc, ← Arrow.comp_assoc _ (g.Rpush _).arrow,
      Hom.Rcounit_Rpush, Arrow.comp_assoc g.god.arrow]
    exact c.eta_turn.nat c'.eta_turn (c.u_nat c' e)
  exact fun _ _ => (map D.x).intoPush_ext rfl

end

def bc : (const (EtSite P) A.Rsections).Hom ((map D.x).Rpush c.B) :=
  (constCounit _).comp (.const _ (((map D.x).globalToPush _).comp c.a.rg))

lemma bc_app (p : (EtSite P).pt) :
    c.bc.app p = ((map D.x).toStalk _ p).comp c.a.rg := rfl

lemma bc_nat {f : A.Hom A'} {g : c.B.Hom c'.B}
    (e : c'.a.comp f.arrow = g.arrow.comp c.a) :
    c'.bc.comp (.const _ f.rg) = (g.Rpush (map D.x)).comp c.bc := by
  have h := congrArg Arrow.rg e
  rw [Arrow.rg_comp, Arrow.rg_comp, Hom.rg_arrow, Hom.rg_arrow] at h
  refine Hom.ext (fun p => ?_)
  rw [Hom.comp_app, bc_app, Hom.const_app, Cx.Hom.comp_assoc, h, ← Cx.Hom.comp_assoc,
    ← Hom.toStalk, Cx.Hom.comp_assoc, Hom.comp_app, bc_app]

lemma bc_qiso [EtProperBaseChange.{u}] [Fact l.Prime] : c.bc.Qiso := by
  have h := (EtProperBaseChange.bc D.sq c.good.bdd
    (c.good.kill.isTorsion (Fact.out (p := l.Prime)).pos)).arrow c.a c.base c.pull
  have sq : (map D.f).comp (map D.x) = (map D.f).comp c.a.base := by
    rw [c.base]
    exact EtSite.cart D.sq
  intro p
  rw [bc_app, ← Arrow.toStalk _ sq]
  exact (h p).comp ((map D.f).toStalk_qiso _ (D.center _))

variable [EtIntegralBC.{u}] [EtProperBaseChange.{u}] [Fact l.Prime]

def roof : Roof l (A.shift (-m)) (const (EtSite P) A.Rsections) where
  mid := (map D.x).Rpush c.B
  hmid := ⟨c.goodB.kill.Rpush _, c.goodB.bdd.Rpush _⟩
  right := ⟨(c.good.kill.god.sectionCx _).const _,
    Cx.BoundedBelow.const (c.good.bdd.imp (fun _ h => h.Rsections)) _⟩
  map := c.eta
  den := c.bc
  qiso := c.bc_qiso

lemma roof_nat [EtIntegralBC.{v}] [EtProperBaseChange.{v}]
    (f : A.Hom A') {U : Sh (EtSite P)} {i : ℤ} (a : h U (A.shift (-m)) i) :
    c'.roof.send U i (hm U (f.shift (-m)) i a) =
      hm U (.const _ f.rg) i (c.roof.send U i a) := by
  obtain ⟨g, e⟩ := over c c' f
  exact c.roof.compatible c'.roof _ _ _ (c.eta_nat c' e) (c.bc_nat c' e) a

end Choice

end Diag

/-! ## Constant coefficients -/

open Et

abbrev topD (S : Site) := Sh.const S Unit
abbrev sing (l : ℕ) (i : ℤ) := Cx.single i (ZMod l)
abbrev L (l : ℕ) (P : Scheme.{0}) (i : ℤ) := const (EtSite P) (sing l i)
abbrev Lambda (l : ℕ) (P : Scheme.{0}) := L l P 0

def gen (l : ℕ) (P : Scheme.{0}) (i : ℤ) :
    Generator l (topD _) (L l P i) i where
  x := (constUnit _ _).f i (Cx.single.mk i 1)
  sub _ := inferInstanceAs (Subsingleton Unit)
  basis _ _ :=
    ⟨AddEquiv.ofBijective Cx.single.val
      ⟨fun _ _ => Cx.single.ext, fun x => ⟨Cx.single.mk i x,rfl⟩⟩, rfl⟩
  zero _ {_} h := Cx.single.subsingleton (fun e => h ⟨e,⟨()⟩⟩)

lemma xi_gen (l : ℕ) (P : Scheme.{0}) (i : ℤ) :
    (gen l P i).xi = Hirsch.constant P (Hirsch.one (ZMod l) i) := by
  rw [Generator.xi, Hirsch.constant, Hirsch.one, constRUnit, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply]
  rw [Cx.single.HEquiv_symm_apply, Cx.Hom.H_cl _ (Cx.single.cycle _)]
  rfl

lemma xi_gen_zero (l : ℕ) (P : Scheme.{0}) :
    (gen l P 0).xi = constClass P (1 : ZMod l) := by
  rw [Generator.xi, Cx.Hom.H_cl _ (gen l P 0).cycle, ← cl_aug]
  rfl

def sourceGen (l : ℕ) (P : Scheme.{0}) (m : ℤ) :
    Generator l (topD _) ((Lambda l P).shift (-m)) m :=
  (gen l P 0).shift (add_neg_cancel m)

namespace Diag
variable (D : Diag l m P)

def unit : D.Choice (Lambda l P) where
  good := (gen l P 0).good
  B := Lambda l D.Z
  goodB := (gen l D.Z 0).good
  a := .const (map D.y) (.id _)
  base := rfl
  pull := fun _ _ => Function.bijective_id

lemma pair_unit : D.unit.pair = coeffCupMul D.Z (ZMod l) := by
  rw [← Hirsch.scalarPair_coeff]
  have h : D.unit.pair.Maps (scalarPair (ZMod l) (Lambda l D.Z))
      (.id _) (.id _) (.id _) :=
    @Hom.Linear.maps_scalarPair _ (ZMod l) _ _ D.unit.goodB.kill.scalar (Lambda l D.Z)
      inferInstance (.id _) (@Hom.linear_zmod _ l _ (Lambda l D.Z) D.unit.goodB.kill.scalar
        inferInstance (.id _))
  ext p i j k e x y
  exact h p e x y

lemma u_unit :
    D.unit.u.global.f m (sourceGen l P m).x = D.z := by
  rw [Choice.u, sourceGen, act_shift_x, pair_unit]
  exact cupMul_dga.mul_one D.z

variable [EtIntegralBC.{0}] [EtProperBaseChange.{0}] [Fact l.Prime]

def value : Hirsch.coeH P (Et.cochain (ZMod l) P) m :=
  D.unit.roof.send (topD _) m (sourceGen l P m).xi

/-- The diagonal class is the value on the unit, in the Leray-Hirsch
presentation of the cohomology of the product. -/
lemma send_value :
    Hirsch.send D.x (Et.pull (ZMod l) D.y) m D.value = D.δ := by
  rw [Hirsch.send_eq]
  change ((((map D.x).Rcounit D.unit.B).comp D.unit.bc.arrow).rg.H m D.value) =
    D.unit.B.augment.rg.H m D.δ
  have he : D.unit.bc.rg.H m D.value = D.unit.eta.rg.H m (sourceGen l P m).xi :=
    D.unit.roof.den_send _
  rw [Arrow.rg_comp, Hom.rg_arrow, Cx.Hom.comp_H, AddMonoidHom.comp_apply, he]
  have xi : (sourceGen l P m).xi = ((Lambda l P).shift (-m)).intoRsections.H m
      ((globalCx _).cl (sourceGen l P m).x) := rfl
  rw [← Hom.rg_arrow D.unit.eta, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Arrow.rg_comp,
    xi, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Arrow.intoRsections,
    D.unit.eta_turn.global, Cx.Hom.comp_H, AddMonoidHom.comp_apply,
    Cx.Hom.H_cl _ (sourceGen l P m).cycle, u_unit,
    D.unit.B.augment_rg_H D.unit.goodB.bdd]
  rfl

end Diag

/-! ## Leading terms -/

/-- Span of external products with prescribed right factor degrees. -/
inductive Span (x y : Z ⟶ P) (s : ℤ → Prop) : cohom (ZMod l) Z m → Prop where
  | zero : Span x y s 0
  | add {a b} : Span x y s a → Span x y s b → Span x y s (a + b)
  | cup {i j : ℤ} (e : i+j=m) (hj : s j) (a : cohom (ZMod l) P i) (b : cohom (ZMod l) P j) :
      Span x y s (cupH e (pullH _ x i a) (pullH _ y j b))

namespace Diag
variable (D : Diag l m P)

/-- Rightmost and leftmost terms of δ. -/
structure Leading (t : cohom (ZMod l) P m) : Prop where
  ne_zero : t ≠ 0
  left : Span D.x D.y (0 < ·) (D.δ - pullH _ D.x m t)
  right : Span D.x D.y (· < m) (D.δ - pullH _ D.y m t)

variable [EtProperBaseChange.{0}] [Fact l.Prime]

def send : Hirsch.coeH P (cochain (ZMod l) P) m ≃+ cohom (ZMod l) D.Z m :=
  AddEquiv.ofBijective (Hirsch.send D.x (Et.pull (ZMod l) D.y) m)
    (Hirsch.bijective_send_pull (fun _ => isOfFinAddOrder_of_finite _) D.sq D.center m)

lemma send_act {i j} (e : i+j=m) (a : cohom (ZMod l) P i) (b : cohom (ZMod l) P j) :
    D.send (Hirsch.act e a (Hirsch.constant P b)) =
      cupH e (pullH _ D.x i a) (pullH _ D.y j b) := by
  rw [send, AddEquiv.ofBijective_apply, Hirsch.send_act _ _ ((Et.pull _ D.y).linear_zmod (n := l)),
    Hirsch.send_constant]
  rfl

lemma kills_span {i : ℤ} (τ : cochain (ZMod l) P ⟶ₖ sing l i)
    {s : ℤ → Prop} (hi : ¬ s i) {z : cohom (ZMod l) D.Z m}
    (hz : Span D.x D.y s z) :
    Hirsch.pushK P τ (D.send.symm z) = 0 := by
  induction hz with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | @cup _ j e hj a b =>
    have : Subsingleton ((sing l i).E j) :=
      Cx.single.subsingleton fun h => hi (h ▸ hj)
    have : τ.H j b = 0 := Subsingleton.elim ..
    rw [← send_act, AddEquiv.symm_apply_apply, Hirsch.pushK_act _ τ.linear_zmod,
      Hirsch.pushK_constant, this, map_zero, map_zero]

variable [EtIntegralBC.{0}]

lemma projection {i : ℤ} (τ : cochain (ZMod l) P ⟶ₖ sing l i)
    (w : Hirsch.coeH P (cochain (ZMod l) P) m)
    {s : ℤ → Prop} (hi : ¬ s i) (hz : Span D.x D.y s (D.δ - D.send w)) :
    Hirsch.pushK P τ D.value = Hirsch.pushK P τ w := by
  have h := kills_span D τ hi hz
  rw [← show D.send D.value = D.δ from D.send_value, map_sub, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply, map_sub, sub_eq_zero] at h
  exact h

variable {D} {t : cohom (ZMod l) P m}

lemma Leading.evaluate_right (ht : D.Leading t)
    (τ : cochain (ZMod l) P ⟶ₖ sing l m)
    (e : τ.H m t = Hirsch.one (ZMod l) m) :
    Hirsch.pushK P τ D.value = (gen l P m).xi := by
  rw [projection D τ (Hirsch.constant P t) (s := (· < m)) (lt_irrefl _),
    Hirsch.pushK_constant, e, xi_gen]
  rw [show D.send (Hirsch.constant P t) = pullH _ D.y m t from Hirsch.send_constant ..]
  exact ht.right

lemma Leading.evaluate_left (ht : D.Leading t)
    (τ : cochain (ZMod l) P ⟶ₖ sing l 0)
    (e : τ.H 0 (gen l P 0).xi = Hirsch.one (ZMod l) 0) :
    Hirsch.pushK P τ D.value ≠ 0 := by
  rw [projection D τ (Hirsch.act (add_zero m) t (Hirsch.constant P (gen l P 0).xi))
      (s := (0 < ·)) (lt_irrefl _),
    Hirsch.pushK_act _ τ.linear_zmod, Hirsch.pushK_constant, e]
  · intro h
    apply ht.ne_zero
    apply (Hirsch.act_bijective _ _ (add_zero m)).1
    dsimp only
    rw [h, map_zero]
    rfl
  · rw [send_act, xi_gen_zero, pullH_constClass, cupH_one]
    exact ht.left

end Diag

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD
