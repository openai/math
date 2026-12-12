module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Model
public import OAI.NumberTheory.Transcendence.Geo.Log.DR
public import OAI.NumberTheory.Transcendence.Deep.Frob.Hcell

/-!
# Crystalline operations (cohomology)

This file defines an interface, not the construction itself. Units and
scalar actions are included, but not cup products or filtrations here.

* API for relative de Rham cohomology `LogFam.hcell` (based on
  `LogFam.DR`, use `drScalar`).
* `Deep.Crys.Op`. A `Model.Map` acts by pullback on relative log de Rham
  cohomology of cells, assuming good (`HasCoord`) target, functorially
  and compatibly with pullback along lifts.
* `Op.abs` absolute Frobenius in presence of a Frobenius lift on a PD
  base; `Op.frob` for a base ring with p nilpotent and canonical PD.
* `Op.test_abs`, `Op.test_frob` compute via possibly singular test families
  where Frobenius lifts.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

section
variable {J I : Type*} [Category* J] [Category* I]

instance {S : Site} (M : CDGASh S) : Unique (M.ConstMap ℤ) where
  default := .ofSections (Int.castRingHom _)
  uniq _ := CDGASh.ConstMap.ext (funext fun _ => Subsingleton.elim ..)

namespace CDGACoeffs

variable {S : Sites J} {T : Sites J}

instance (M : CDGACoeffs S) : Unique (M.ConstMap ℤ) where
  default := {
    app _ := default
    naturality _ := Subsingleton.elim ..
  }
  uniq _ := ConstMap.ext (funext fun _ => Subsingleton.elim ..)

def hunit (M : CDGACoeffs S) (A : Cell J) (i : ℤ) :
    S.hcellZ A i →+ M.cx.hcell A i :=
  (default : M.ConstMap ℤ).single.hcell A i

lemma hunit_eq {M : CDGACoeffs S} (c : M.ConstMap ℤ) (A : Cell J) (i : ℤ) :
    M.hunit A i = c.single.hcell A i := by
  rw [Subsingleton.elim c default]
  rfl

lemma hunit_naturality {M : CDGACoeffs S} {N : CDGACoeffs T}
    (u : M.Arrow N) (A : Cell J) (i : ℤ) (x) :
    u.cx.hcell A i (M.hunit A i x) =
      N.hunit A i (u.base.hcellZ A i x) := by
  have h : (default : M.ConstMap ℤ).Maps default (.id _) u := Subsingleton.elim ..
  have e := h.single
  rw [show (RingHom.id ℤ).toAddMonoidHom = AddMonoidHom.id ℤ from rfl, Cx.single.map_id] at e
  rw [hunit, hunit, ← Coeffs.Hom.hcell_arrow, ← Coeffs.Hom.hcell_arrow]
  exact Coeffs.Arrow.hcell_square e A i x

end CDGACoeffs

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg

namespace LogFam

variable {S T U : LogSch}

abbrev hcell (F : J ⥤ LogFam S) (A : Cell J) (i : ℤ) := (A.coh (DR F)).H i

def hunit (F : J ⥤ LogFam S) (A : Cell J) (i : ℤ) :
    (sites F).hcellZ A i →+ hcell F A i :=
  (forms F).hunit A i

def hpull (F : J ⥤ LogFam S) {A B : Cell J} (g : A ⟶ B) (i : ℤ) :
    hcell F B i →+ hcell F A i :=
  (Cell.pull (DR F) g).H i

def hpre (F : J ⥤ LogFam S) (K : I ⥤ J) (A : Cell I) (i : ℤ) :
    hcell F (A.map K) i ≃+ hcell (K ⋙ F) A i :=
  Cx.isoH (A.cohMapIso K (DR F)) i

namespace DMap

variable {F : J ⥤ LogFam S} {G : J ⥤ LogFam T} {H : J ⥤ LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}

def hcell (f : DMap F G u) (A : Cell J) (i : ℤ) : hcell G A i →+ hcell F A i :=
  (A.cohNat f.dr).H i

@[simp] lemma hcell_id (A : Cell J) (i : ℤ) :
    (ofHom (𝟙 F)).hcell A i = AddMonoidHom.id _ := by
  rw [hcell, dr_id, Cell.cohNat_id, Cx.Hom.id_H]

lemma hcell_comp (f : DMap F G u) (g : DMap G H v) (A : Cell J) (i : ℤ) :
    (g.comp f).hcell A i = (f.hcell A i).comp (g.hcell A i) := by
  simp only [hcell, dr_comp, Cell.cohNat_comp, Cx.Hom.comp_H]

lemma hcell_congr (f : DMap F G u) {u' : S ⟶ T} (g : DMap F G u')
    (h : ∀ j, (f.app j).hom = (g.app j).hom) (A : Cell J) (i : ℤ) :
    f.hcell A i = g.hcell A i := by
  rw [hcell, dr_congr h]
  rfl

@[simp] lemma hcell_castBase (f : DMap F G u) {u' : S ⟶ T} (e : u = u') (A : Cell J) (i : ℤ) :
    (f.castBase e).hcell A i = f.hcell A i := rfl

lemma hcell_smul (f : DMap F G u)
    {K L : Type} [CommRing K] [CommRing L]
    {α : K →+* T.X.𝒪.Sections} {β : L →+* S.X.𝒪.Sections}
    (σ : K →+* L) (h : ∀ r, u.mapSec (α r) = β (σ r))
    (A : Cell J) (i : ℤ) (r : K) (x) :
    letI := drScalar G α
    letI := drScalar F β
    f.hcell A i (r • x) = σ r • f.hcell A i x := by
  let := drScalar G α
  let := drScalar F β
  exact (Cell.cohNat_semilinear (f.dr_semi σ h)).H_smul r x

lemma hcell_hunit (f : DMap F G u) (A : Cell J) (i : ℤ) (x) :
    f.hcell A i (hunit G A i x) = hunit F A i (f.sitesMap.hcellZ A i x) :=
  CDGACoeffs.hunit_naturality f.formsMap.arrow A i x

lemma hcell_naturality (f : DMap F G u) {A B : Cell J} (g : A ⟶ B) (i : ℤ) (x) :
    hpull F g i (f.hcell B i x) =
      f.hcell A i (hpull G g i x) :=
  Cx.Hom.H_square (Cell.cohNat_naturality ..) i x

lemma hcell_whisker (f : DMap F G u) (K : I ⥤ J) (A : Cell I) (i : ℤ) (x) :
    hpre F K A i (f.hcell _ i x) =
      (f.whisker K).hcell A i (hpre G K A i x) :=
  Cx.Hom.H_square (Cell.cohMapIso_nat ..) i x

end DMap
end LogFam
end

namespace Deep.Crys

open LogFam

abbrev Base.sec (a : Base) : a.B.A →+* a.S.X.𝒪.Sections :=
  a.chart.sections.ring

lemma Base.Hom.map_sec {a b : Base} (u : a ⟶ b) (r) :
    u.hom.mapSec (b.sec r) = a.sec (u.scal.ring r) :=
  congrArg (fun c : LogSch.Chart b.B a.S => c.sections.ring r) u.pull

lemma HasCoord.whisker {J I : Type} [SmallCategory J] [SmallCategory I]
    {S : LogSch} {F : J ⥤ LogFam S} (h : HasCoord F) (K : I ⥤ J) :
    HasCoord (K ⋙ F) := fun i => h (K.obj i)

abbrev PullData :=
  ∀ {J : Type} [SmallCategory J] {a b : Base} {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S}
  {X : Model a F} {Y : Model b G}, X.Map Y → HasCoord G → (A : Cell J) → (i : ℤ) →
    (hcell G A i →+ hcell F A i)

/-- Interface for pullback along maps of reductions, on finite-level
de Rham cohomology. The interface does not assert a particular
construction or uniqueness. -/
structure Op where
  pull : PullData
  pull_id {J : Type} [SmallCategory J] {a : Base} {F : J ⥤ LogFam a.S}
      (X : Model a F) (h : HasCoord F) (A : Cell J) (i : ℤ) :
    pull X.id h A i = AddMonoidHom.id _
  pull_pre {J : Type} [SmallCategory J] {a b c : Base}
      {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S} {H : J ⥤ LogFam c.S}
      (X : Model a F) {Y : Model b G} {Z : Model c H}
      (u : a ⟶ b) (f : DMap F G u.hom) (g : Y.Map Z) (k : HasCoord H) (A : Cell J) (i : ℤ) :
    pull ((X.ofLift Y u f).trans g) k A i = (f.hcell A i).comp (pull g k A i)
  pull_trans {J : Type} [SmallCategory J] {a b c : Base}
      {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S} {H : J ⥤ LogFam c.S}
      {X : Model a F} {Y : Model b G} {Z : Model c H}
      (f : X.Map Y) (g : Y.Map Z) (h : HasCoord G) (k : HasCoord H) (A : Cell J) (i : ℤ) :
    pull (f.trans g) k A i = (pull f h A i).comp (pull g k A i)
  pull_smul {J : Type} [SmallCategory J] {a b : Base}
      {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S}
      {X : Model a F} {Y : Model b G} (f : X.Map Y) (h : HasCoord G)
      (A : Cell J) (i : ℤ) (r : b.B.A) (x) :
    letI := drScalar G b.sec
    letI := drScalar F a.sec
    pull f h A i (r • x) = f.base.scal.ring r • pull f h A i x
  pull_naturality {J : Type} [SmallCategory J] {a b : Base}
      {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S}
      {X : Model a F} {Y : Model b G} (f : X.Map Y) (h : HasCoord G)
      {A B : Cell J} (g : A ⟶ B) (i : ℤ) (x) :
    hpull F g i (pull f h B i x) = pull f h A i (hpull G g i x)
  pull_whisker {I : Type} [SmallCategory I]
      {J : Type} [SmallCategory J] {a b : Base}
      {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S}
      {X : Model a F} {Y : Model b G} (f : X.Map Y) (h : HasCoord G)
      (K : I ⥤ J) (A : Cell I) (i : ℤ) (x) :
    hpre F K A i (pull f h _ i x) =
      pull (f.whisker K) (h.whisker K) A i (hpre G K A i x)
  pull_hunit {J : Type} [SmallCategory J] {a b : Base}
      {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S}
      {X : Model a F} {Y : Model b G} (f : X.Map Y) (h : HasCoord G)
      (A : Cell J) (i : ℤ) (x : (sites G).hcellZ A i) (y : (sites F).hcellZ A i)
      (w : f.sp.sitesMap.hcellZ A i (Y.ι.sitesMap.hcellZ A i x) =
        X.ι.sitesMap.hcellZ A i y) :
    pull f h A i (hunit G A i x) = hunit F A i y

namespace Op

variable {J : Type} [SmallCategory J] {a b c d : Base}
variable {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S}

lemma ext {o o' : Op} (h : @pull o = @pull o') : o = o' := by
  cases o
  cases o'
  congr

variable (o : Op)

attribute [simp] pull_id

lemma pull_ofLift (X : Model a F) (Y : Model b G)
    (u : a ⟶ b) (f : DMap F G u.hom) (h : HasCoord G) (A : Cell J) (i : ℤ) :
    o.pull (X.ofLift Y u f) h A i = f.hcell A i := by
  simpa using o.pull_pre X u f Y.id h A i

lemma pull_square {F' : J ⥤ LogFam c.S} {G' : J ⥤ LogFam d.S}
    {X : Model a F} {Y : Model b G} {X' : Model c F'} {Y' : Model d G'}
    {f : X.Map Y} {f' : X'.Map Y'}
    {u : a ⟶ c} {v : b ⟶ d} {g : DMap F F' u.hom} {h : DMap G G' v.hom}
    (e : f.trans (Y.ofLift Y' v h) = (X.ofLift X' u g).trans f')
    (k : HasCoord G) (k' : HasCoord G') (A : Cell J) (i : ℤ) (x) :
    o.pull f k A i (h.hcell A i x) = g.hcell A i (o.pull f' k' A i x) := by
  rw [← o.pull_ofLift Y Y' v h k',
    ← AddMonoidHom.comp_apply, ← o.pull_trans, e, o.pull_pre]
  rfl

end Op

/-! ### Absolute Frobenius -/

variable {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J]
variable {a b : Base} {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S}

structure Base.Lift (a : Base) (p : ℕ) [Fact p.Prime] where
  modp : a.S₀.IsMod p
  φ : a ⟶ a
  sp : φ.sp = LogSch.frob p modp

abbrev Base.Lift.map (l : a.Lift p) (X : Model a F) : X.Map X :=
  X.absFrob l.modp l.φ l.sp

lemma Base.Lift.map_whisker (l : a.Lift p) (X : Model a F)
    {I : Type} [SmallCategory I] (K : I ⥤ J) :
    (l.map X).whisker K = l.map (X.whisker K) :=
  Model.Map.ext rfl (fun _ => rfl)

lemma Base.Lift.naturality (l : a.Lift p) (m : b.Lift p)
    {X : Model a F} {Y : Model b G} (f : X.Map Y)
    (sq : f.base ≫ m.φ = l.φ ≫ f.base) :
    (l.map X).trans f = f.trans (m.map Y) :=
  (Model.absFrob_naturality _ _ _ _ _ _ _ sq).symm

namespace Op

variable (o : Op) (l : a.Lift p) (m : b.Lift p)

def abs (h : HasCoord F) (A : Cell J) (i : ℤ) :
    hcell F A i →+ hcell F A i :=
  o.pull (l.map (Model.standard a F h)) h A i

lemma abs_eq (X : Model a F) (h : HasCoord F) (A : Cell J) (i : ℤ) :
    o.abs l h A i = o.pull (l.map X) h A i := by
  let Z := Model.standard a F h
  have s := l.naturality l (Z.ofLift X (𝟙 _) (.ofHom (𝟙 _))) (by simp)
  ext x
  simpa [abs] using o.pull_square s h h A i x

lemma abs_smul (h : HasCoord F) (A : Cell J) (i : ℤ) (r : a.B.A) (x) :
    letI := drScalar F a.sec
    o.abs l h A i (r • x) = l.φ.scal.ring r • o.abs l h A i x :=
  o.pull_smul _ h A i r x

lemma abs_naturality (h : HasCoord F) (k : HasCoord G)
    (u : a ⟶ b) (f : DMap F G u.hom)
    (sq : u ≫ m.φ = l.φ ≫ u) (A : Cell J) (i : ℤ) (x) :
    o.abs l h A i (f.hcell A i x) = f.hcell A i (o.abs m k A i x) :=
  o.pull_square (l.naturality m
    (Model.ofLift (.standard a F h) (.standard b G k) u f) sq) h k A i x

lemma abs_hpull (h : HasCoord F) {A B : Cell J} (f : A ⟶ B) (i : ℤ) (x) :
    hpull F f i (o.abs l h B i x) =
      o.abs l h A i (hpull F f i x) :=
  o.pull_naturality ..

lemma abs_whisker (h : HasCoord F) {I : Type} [SmallCategory I]
    (K : I ⥤ J) (A : Cell I) (i : ℤ) (x) :
    hpre F K A i (o.abs l h _ i x) =
      o.abs l (h.whisker K) A i (hpre F K A i x) := by
  rw [abs, o.pull_whisker, l.map_whisker, ← o.abs_eq]

/-- Test an absolute operation on a possibly singular source. It is
enough that the Frobenius twist of the map to the target lifts; no
endomorphism of the source is needed. -/
lemma test_abs (X : Model a F) (k : HasCoord G)
    (u : a ⟶ b) (f : DMap F G u.hom) (g : DMap F G (u ≫ m.φ).hom)
    (e : ∀ j, LogSch.frob p ((m.modp.map u.sp).map (X.special.obj j).π) ≫
        (X.ι.app j).hom ≫ (f.app j).hom = (X.ι.app j).hom ≫ (g.app j).hom)
    (A : Cell J) (i : ℤ) (x) :
    f.hcell A i (o.abs m k A i x) = g.hcell A i x := by
  let Y := Model.standard b G k
  have eq : (X.ofLift Y u f).trans (m.map Y) = X.ofLift Y _ g := by
    refine Model.Map.ext rfl (fun j => (cancel_mono (Y.ι.app j).hom).mp ?_)
    rw [Model.ofLift_app, Model.Map.trans_app, Base.Lift.map, Model.absFrob_app,
      Category.assoc, LogSch.frob_naturality_assoc p ((m.modp.map u.sp).map (X.special.obj j).π),
      Model.ofLift_app, e]
  rw [o.abs_eq m Y, ← AddMonoidHom.comp_apply, ← o.pull_pre X u, eq, o.pull_ofLift]

end Op

end Deep.Crys

namespace Deep.Crys

variable {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J]
variable {R S k k' : Type} [CommRing R] [CommRing S] [CommRing k] [CommRing k']

open LogFam LogSch

namespace Data

def hom (a : Data R k) (b : Data S k')
    (g : R →+* S) (dp : a.pd.pd.IsDPMorphism b.pd.pd g) : b.base ⟶ a.base :=
  Base.homMk (Prelog.unitsMap g).bundle (unitsMap (Sp.map g))
    (Hom.pull_unitsChart _) dp

@[simp] lemma hom_hom (a : Data R k) (b : Data S k') (g : R →+* S) (dp) :
    (a.hom b g dp).hom = unitsMap (Sp.map g) := rfl

@[simp] lemma hom_scal (a : Data R k) (b : Data S k') (g : R →+* S) (dp) :
    (a.hom b g dp).scal = (Prelog.unitsMap g).bundle := rfl

omit [Fact p.Prime] in
lemma modp (a : Data R k) (h : (p : R) ∈ a.pd.ideal) : (p : k) = 0 := by
  rw [← a.ker, RingHom.mem_ker, map_natCast] at h
  exact h

section

variable (a : Data R k) (h : (p : R) ∈ a.pd.ideal)
    (φ : R →+* R) (dp : a.pd.pd.IsDPMorphism a.pd.pd φ)
    (e : ∀ r, φ r - r ^ p ∈ a.pd.ideal)

def lift : a.base.Lift p where
  modp := Scheme.natCast_zero_Sp p (a.modp h)
  φ := a.map a φ dp (Scheme.powMapChar k p (a.modp h) 1) (RingHom.ext fun r => by
    change a.red r ^ (p ^ 1) = a.red (φ r)
    have t := e r
    rw [← a.ker, RingHom.mem_ker, map_sub, map_pow, sub_eq_zero] at t
    rw [pow_one, t])
  sp := toUnits_ext (Scheme.iterateFrobenius_Sp' p (a.modp h) 1).symm

@[simp] lemma lift_φ_hom : (a.lift h φ dp e).φ.hom = unitsMap (Sp.map φ) := rfl

@[simp] lemma lift_φ_scal : (a.lift h φ dp e).φ.scal = (Prelog.unitsMap φ).bundle := rfl

end

@[implicit_reducible]
def canon (h : IsNilpotent (p : R)) : Data R (R ⧸ Ideal.span {(p : R)}) :=
  thick h _ Ideal.Quotient.mk_surjective Ideal.mk_ker

@[simp] lemma canon_pd (h : IsNilpotent (p : R)) :
    (canon h).pd = MainPD.canon h := rfl

@[simp] lemma canon_red (h : IsNilpotent (p : R)) :
    (canon h).red = Ideal.Quotient.mk _ := rfl

end Data

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space LogFam.spaceScalar

/-- Scalars on a trivial-log affine. -/
abbrev scalars (R : Type) [CommRing R] : R →+* (Sp R).𝒪.Sections :=
  (unitsChart R).sections.ring

lemma map_scalars (f : R →+* S) (r : R) :
    (unitsMap (Sp.map f)).mapSec (scalars R r) = scalars S (f r) :=
  congrArg (fun c => c.sections.ring r) (Hom.pull_unitsChart f)

lemma Data.base_sec (a : Data R k) : a.base.sec = scalars R := rfl

lemma Op.pull_smul_data (o : Op)
    (a : Data R k) (b : Data S k')
    {F : J ⥤ LogFam a.base.S} {G : J ⥤ LogFam b.base.S}
    {X : Model a.base F} {Y : Model b.base G}
    (f : X.Map Y) (h : HasCoord G) (A : Cell J) (i : ℤ) (r : b.base.B.A) (x) :
    letI := drScalar G b.base.sec
    letI := drScalar F a.base.sec
    o.pull f h A i (r • x) = f.base.scal.ring r • o.pull f h A i x :=
  o.pull_smul f h A i r x

/-- Endomorphism of a ring of finite p-primary exponent, lifting Frobenius. -/
structure Pad (p : ℕ) (R : Type) [CommRing R] where
  nil : IsNilpotent (p : R)
  φ : R →+* R
  modp (x : R) : (p : R) ∣ φ x - x ^ p

namespace Pad
variable (r : Pad p R) (s : Pad p S)

abbrev base := (Data.canon r.nil).base

def lift : r.base.Lift p :=
  (Data.canon r.nil).lift (by simp) r.φ (MainPD.canon_compatible ..)
    (by simpa [Ideal.mem_span_singleton] using r.modp)

@[simp] lemma lift_hom : r.lift.φ.hom = unitsMap (Sp.map r.φ) := rfl

@[simp] lemma lift_scal : r.lift.φ.scal.ring = r.φ := rfl

def hom (f : R →+* S) : s.base ⟶ r.base :=
  (Data.canon r.nil).hom (Data.canon s.nil) f (MainPD.canon_compatible ..)

lemma comm (f : R →+* S) (e : f.comp r.φ = s.φ.comp f) :
    r.hom s f ≫ r.lift.φ = s.lift.φ ≫ r.hom s f :=
  (Data.canon s.nil).base_ext _ e

end Pad

namespace Op

variable (o : Op) (r : Pad p R) (s : Pad p S)
variable {F : J ⥤ LogFam (units (Sp R))} {G : J ⥤ LogFam (units (Sp S))}

/-- Standard absolute Frobenius over a p-primary base ring with
a Frobenius lift. Works also with log structures upstairs. -/
def frob (h : HasCoord F) (A : Cell J) (i : ℤ) : hcell F A i →+ hcell F A i :=
  o.abs r.lift h A i

lemma frob_smul (h : HasCoord F) (A : Cell J) (i : ℤ) (a : R) (x) :
    letI := drScalar F (scalars R)
    o.frob r h A i (a • x) = r.φ a • o.frob r h A i x :=
  o.abs_smul r.lift h A i a x

lemma frob_naturality (h : HasCoord F) (k : HasCoord G) (f : R →+* S)
    (e : f.comp r.φ = s.φ.comp f) (g : DMap G F (unitsMap (Sp.map f))) (A : Cell J) (i : ℤ) (x) :
    o.frob s k A i (g.hcell A i x) = g.hcell A i (o.frob r h A i x) :=
  o.abs_naturality s.lift r.lift k h (r.hom s f) g (r.comm s f e) A i x

lemma frob_hpull (h : HasCoord F) {A B : Cell J} (f : A ⟶ B) (i : ℤ) (x) :
    hpull F f i (o.frob r h B i x) = o.frob r h A i (hpull F f i x) :=
  o.abs_hpull r.lift h f i x

lemma frob_whisker (h : HasCoord F) {I : Type} [SmallCategory I] (K : I ⥤ J) (A : Cell I) (i : ℤ) (x) :
    hpre F K A i (o.frob r h _ i x) = o.frob r (h.whisker K) A i (hpre F K A i x) :=
  o.abs_whisker r.lift h K A i x

lemma frob_eq (h : HasCoord F) (a : Data R k)
    (dp : (MainPD.canon r.nil).pd.IsDPMorphism a.pd.pd (RingHom.id R))
    (l : a.base.Lift p) (e : l.φ.scal.ring = r.φ) (A : Cell J) (i : ℤ) :
    o.frob r h A i = o.abs l h A i := by
  let b := Data.canon r.nil
  let u : a.base ⟶ r.base := b.hom a _ dp
  have g : 𝟙 (units (Sp R)) = u.hom := by
    change _ = unitsMap (Sp.map (RingHom.id R))
    simp
  have sq : u ≫ r.lift.φ = l.φ ≫ u := by
    apply a.base_ext b
    change (RingHom.id R).comp r.φ = l.φ.scal.ring.comp (RingHom.id R)
    simp only [e, RingHom.id_comp, RingHom.comp_id]
  ext x
  have m := (o.abs_naturality l r.lift h h u
    ((DMap.ofHom (𝟙 F)).castBase g) sq A i x).symm
  rw [DMap.hcell_castBase, DMap.hcell_id] at m
  exact m

end Op

/-- A lift of Frobenius on a log scheme (checked by all characteristic p tests). -/
def Lifts (p : ℕ) [Fact p.Prime] {X : LogSch} (ψ : X ⟶ X) : Prop :=
  ∀ (T : LogSch) (ht : T.IsMod p) (u : T ⟶ X), LogSch.frob p ht ≫ u = u ≫ ψ

lemma lifts_sp (ψ : R →+* R) (e : ∀ x, (p : R) ∣ ψ x - x ^ p) :
    Lifts p (unitsMap (Sp.map ψ)) := by
  intro T ht u
  have hp : (p : T.X.Raw) = 0 := by
    funext x
    change (p : T.X.Os x) = 0
    rw [← map_natCast (T.X.germOs ⊤ x trivial), ht, map_zero]
  apply toUnits_ext
  change T.X.frobenius p ht ≫ (u.hom : T.X ⟶ Sp R) = u.hom ≫ Sp.map ψ
  generalize (u.hom : T.X ⟶ Sp R) = f
  refine Scheme.Hom.ext_spCoord _ _ fun x => ?_
  have h := map_dvd f.spCoord (e x)
  rw [map_natCast, hp, zero_dvd_iff, map_sub, map_pow, sub_eq_zero] at h
  rw [f.spCoord_comp_map, h, Scheme.Hom.comp_spCoord]
  exact funext fun y => T.X.frobenius_stalkMap p ht y _

lemma Op.test_frob (o : Op) (r : Pad p R)
    {F G : J ⥤ LogFam (units (Sp R))}
    (f : DMap F G (𝟙 _)) (h : HasCoord G)
    (cancel : ∀ j, (F.obj j).total.IsCancel)
    (ψ : DMap F F (unitsMap (Sp.map r.φ)))
    (e : ∀ j, Lifts p (ψ.app j).hom)
    (A : Cell J) (i : ℤ) (x) :
    f.hcell A i (o.frob r h A i x) = ψ.hcell A i (f.hcell A i x) := by
  let X : Model r.base F := ⟨_, dCart F r.base.strict, dCart_isBC F r.base.strict, cancel⟩
  rw [frob, o.test_abs r.lift X h (𝟙 _) f ((f.comp ψ).castBase _), DMap.hcell_castBase,
    DMap.hcell_comp]
  · rfl
  · intro j
    change _ ≫ (X.ι.app j).hom ≫ (f.app j).hom =
      (X.ι.app j).hom ≫ (ψ.app j).hom ≫ (f.app j).hom
    rw [← Category.assoc, e j, Category.assoc]
  · rw [Category.comp_id, Category.id_comp]
    rfl

end Deep.Crys
end OAI.NumberTheory.Transcendence
