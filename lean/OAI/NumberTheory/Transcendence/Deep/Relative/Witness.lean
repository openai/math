module

public import OAI.NumberTheory.Transcendence.Deep.Relative.Lens
public import OAI.NumberTheory.Transcendence.Deep.Et.CellCont
public import OAI.NumberTheory.Transcendence.Deep.Primitive.CellDescent
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-!
# Finite witnesses for cohomology descent and spreading of evaluation

In passing from a base ring to a new one, we use finite witnesses
(finitely many elements on the right) to guarantee that phenomena
occur already for an intermediate ring containing those witnesses:

* Étale classes lift, from continuity for cell cohomology.
* For valuation-site cohomology, vanishing after pullback descends,
  in our setting of a change of lens. Here one uses witnesses on
  both rings of a lens.

The second uses the cell descent theorem, which could also have been
stated as such a continuity conclusion.

We apply these results to spreading to patches. Around any planet and
at given precision, we obtain a valuation-site class on a patch,
in two ways: from a model class by evaluation, or from the corresponding
period tensor by an étale spreading that tracks its coordinate.
These agree on passage to the planet; by valuation-site descent the
agreement too can be spread. Reading it at all specializations from a
sufficiently small patch, and using uniqueness of periods there (in
this finite-precision sense), we conclude that the model class
evaluation has luminous coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Rel
open MeasureET MumfordTate.M PM Arith.Local PX
open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct

attribute [local instance] SchemeU.action
attribute [local irreducible] PM.tray TraySh.U TraySh.U.map TraySh.U.base
attribute [local irreducible] CxSh.Arrow.rg CxSh.sectionCx CxSh.god

namespace Witness

section
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

structure Holds (s : Finset B) (g : C →+* B) : Prop where
  inj : Function.Injective g
  mem : ∀ b ∈ s, b ∈ g.range

lemma through (f : D →+* B) (g : C →+* B) (hi : Function.Injective g)
    (h : ∀ x, f x ∈ g.range) :
    ∃ j : D →+* C, g.comp j = f := by
  choose l hl using h
  let j : D →+* C :=
    { toFun := l
      map_one' := hi (by rw [hl, map_one, map_one])
      map_zero' := hi (by rw [hl, map_zero, map_zero])
      map_add' _ _ := hi (by rw [hl, map_add, map_add, hl, hl])
      map_mul' _ _ := hi (by rw [hl, map_mul, map_mul, hl, hl]) }
  exact ⟨j, RingHom.ext hl⟩

lemma through_finite {i : A →+* D} (hi : i.FiniteType) (f : D →+* B) :
    ∃ s : Finset B, ∀ {C : Type} [CommRing C] (k : A →+* C) (g : C →+* B),
      Holds s g → f.comp i = g.comp k → ∃ j : D →+* C, g.comp j = f := by
  classical
  let := i.toAlgebra
  obtain ⟨⟨s, hs⟩⟩ := hi
  refine ⟨s.image f, fun {C} _ k g hg e => through f g hg.inj fun x => ?_⟩
  have hx : x ∈ Algebra.adjoin A (s : Set D) := by rw [hs]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hg.mem _ (Finset.mem_image_of_mem f hx)
  | algebraMap x => exact ⟨k x, (DFunLike.congr_fun e x).symm⟩
  | add _ _ _ _ hx hy => rw [map_add]; exact g.range.add_mem hx hy
  | mul _ _ _ _ hx hy => rw [map_mul]; exact g.range.mul_mem hx hy

lemma pre_comp (i : Sp A ⟶ Sp B) (j : Sp B ⟶ Sp C) :
    Sp.pre (i ≫ j) = (Sp.pre i).comp (Sp.pre j) := by
  rw [← Sp.pre_map ((Sp.pre i).comp _), Sp.map_comp, Sp.map_pre, Sp.map_pre]

lemma lift_affine {X : Scheme.{0}} [IsAffine X] (a : X ⟶ Sp A) [LocallyOfFiniteType a]
    (b : Sp B ⟶ X) :
    ∃ s : Finset B, ∀ {C : Type} [CommRing C] (k : A →+* C) (g : C →+* B),
      Holds s g → b ≫ a = Sp.map g ≫ Sp.map k → ∃ j, Sp.map g ≫ j = b := by
  let D := Γ(X, ⊤)
  let e : X ≅ Sp D := X.isoSpec
  have h : LocallyOfFiniteType (Sp.map (Sp.pre (e.inv ≫ a))) := by
    rw [Sp.map_pre]
    infer_instance
  have h' : (Sp.pre (e.inv ≫ a)).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h
  obtain ⟨s, hs⟩ := through_finite h' (Sp.pre (b ≫ e.hom))
  refine ⟨s, fun {C} _ k g hg eq => ?_⟩
  obtain ⟨j, hj⟩ := hs k g hg (by
    rw [← pre_comp, Category.assoc, Iso.hom_inv_id_assoc, eq, ← Sp.map_comp, Sp.pre_map])
  exact ⟨Sp.map j ≫ e.inv, by rw [← Category.assoc, ← Sp.map_comp, hj, Sp.map_pre,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

lemma cancel {g : C →+* B} (hi : Function.Injective g) {X : Scheme.{0}} [IsAffine X]
    {i j : Sp C ⟶ X} (h : Sp.map g ≫ i = Sp.map g ≫ j) : i = j := by
  let e : X ≅ Sp (Γ(X, ⊤)) := X.isoSpec
  rw [← cancel_mono e.hom, ← Sp.map_pre (i ≫ _), ← Sp.map_pre (j ≫ _)]
  refine congrArg _ (RingHom.ext fun x => hi ?_)
  have w := congrArg Sp.pre (congrArg (· ≫ e.hom) h)
  rw [Category.assoc, Category.assoc, pre_comp, pre_comp (Sp.map g), Sp.pre_map] at w
  exact DFunLike.congr_fun w x

end

open Cell Spread

section Et

variable {A B : Type} [CommRing A] [CommRing B] {X : Cell (SchFT A)} {Y : Cell (SchFT B)}
  {R : Type} [Ring R] {r : ℤ}
  {a : Sp B ⟶ Sp A} {α : Along Y X a}

/-- Represent a class at finite level, with a witness forcing
intermediate descent. -/
def Represented (α : Along Y X a) (x : Y.Het R r) : Prop :=
  ∃ s : Finset B, ∀ {C : Type} [CommRing C] (k : A →+* C) (g : C →+* B)
    {Z : Cell (SchFT C)} (β : Along Z X (Sp.map k)) (γ : Along Y Z (Sp.map g)),
      Holds s g → Sp.map g ≫ Sp.map k = a → γ.base ≫ β.base = α.base →
      ∃ z, γ.pullHet R r z = x

lemma represented_finite {D : Type} [CommRing D] (d : Sp D ⟶ Sp A)
    [hd : LocallyOfFiniteType d] (p : Sp B ⟶ Sp D) (e : p ≫ d = a)
    (x : (X.bch d).Het R r) :
    Represented α (((isCart_bc X d).lift α p e).pullHet R r x) := by
  obtain ⟨s, hs⟩ := lift_affine d p
  refine ⟨s, fun {C} _ k g Z β γ hg eq h => ?_⟩
  obtain ⟨j, hj⟩ := hs k g hg (e.trans eq.symm)
  have ed : j ≫ d = Sp.map k := cancel hg.inj (by rw [← Category.assoc, hj, e, eq])
  refine ⟨((isCart_bc X d).lift β j ed).pullHet R r x, ?_⟩
  rw [← LinearMap.comp_apply, ← Along.pullHet_comp' _ _ _ _ hj]
  refine congrArg (fun f : Along _ _ _ => f.pullHet R r x) ?_
  apply (isCart_bc X d).hom_ext
  rw [Along.comp'_base, Category.assoc, Along.IsCart.lift_base, Along.IsCart.lift_base, h]

variable [EtCellContinuous.{0}]

section
variable [Algebra A B]

-- Following the same tower setup as in Et.CellCont (finite_act_pullHet).
private abbrev tower := (RingTower.fg A B).spec

private abbrev project (i : WithTop (Finset B)) : (tower (A := A)).obj i ⟶ Sp A :=
  (tower (A := A)).map bot_le ≫ Sp.map
    (algebraMap A (Algebra.adjoin A ((∅ : Finset B) : Set B)))

private lemma represented_aux (e : a = project (A := A) (B := B) ⊤)
    (h : α.IsCart) (x : Y.Het R r) :
    Represented α x := by
  subst a
  obtain ⟨⟨i, hi⟩, y, hy⟩ := EtCellContinuous.surj tower project
    (fun _ _ f => tower.map_comp_assoc bot_le f _) h x
  lift i to Finset B using hi
  rw [← hy]
  have : LocallyOfFiniteType (project (A := A) (i : WithTop (Finset B))) := by
    rw [project]
    change LocallyOfFiniteType (Sp.map _ ≫ Sp.map _)
    rw [← Sp.map_comp]
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr (RingTower.finiteType_fg A B i)
  exact represented_finite (D := Algebra.adjoin A (i : Set B)) _ (hd := this) _ _ y

end

lemma represented (h : α.IsCart) (x : Y.Het R r) :
    Represented α x := by
  let := (Sp.pre a).toAlgebra
  apply represented_aux _ h
  rw [project]
  change a = Sp.map _ ≫ Sp.map _
  rw [← Sp.map_comp]
  exact (Sp.map_pre a).symm

end Et
end Witness

open Witness

variable {S : Stage} {p : ℕ} [Fact p.Prime] {d : Side}

namespace Lens

variable (L : Lens S p d)

abbrev ground : PairScheme := .mk (Sp.map L.incl)

def baseOf : L.pair ⟶ (Functor.const _).obj L.ground where
  app i := ⟨(L.fiber.obj i).π, 𝟙 _, (Category.comp_id _).symm⟩
  naturality _ _ f := Arrow.hom_ext _ _
    (((L.fiber.map f).over).trans (Category.comp_id _).symm) rfl

lemma affine : PairAffine L.ground := ⟨inferInstanceAs (IsAffine (Sp L.A)),
    inferInstanceAs (IsAffine (Sp L.R))⟩

lemma qcqs (i) : PairQCQS (L.pair.obj i) where
  qc_left := (quasiCompact_iff_compactSpace (L.fiber.obj i).π).mp inferInstance
  qs_left := show QuasiSeparatedSpace (L.fiber.obj i).X from
    quasiSeparatedSpace_of_quasiSeparated (L.fiber.obj i).π
  qc_right := inferInstanceAs (CompactSpace (Sp L.R))
  qs_right := inferInstanceAs (QuasiSeparatedSpace (Sp L.R))

variable (m n : ℕ)

abbrev periodCx := (vPlus p (cut m) n L.pair).cdga.cx

lemma bounded (i) : ((L.periodCx m n).obj i).BoundedBelow :=
  let T := (vPlus p (cut m) n L.pair).obj i
  ⟨0, fun x => (T.stalk x).isGE_zero (T.stalk x).nonneg⟩

def Killed (x : L.values m n) {P} (a : P ⟶ L.ground) : Prop :=
  KilledOver (E := L.periodCx m n) (c := S.markCell) (i := S.r) L.baseOf x a

variable {L n}

namespace Map

variable {L' U : Lens S p d} (f : Map n L L')

abbrev ground : L'.ground ⟶ L.ground :=
  ⟨Sp.map f.left, Sp.map f.right, (Sp.map_comp _ _).symm.trans
    ((congrArg Sp.map f.comm.symm).trans (Sp.map_comp _ _))⟩

lemma pb (i) : IsPullback (f.pair.app i) (L'.baseOf.app i) (L.baseOf.app i) f.ground :=
  isPullback_arrow (f.cart.app i).pb (IsPullback.id_vert (Sp.map f.right))

lemma killed_iff (x : L.values m n) :
    L.Killed m n x f.ground ↔ f.pull m x = 0 :=
  KilledOver.cartesian_iff f.pair L'.baseOf f.pb
    (pullPlus p (cut m) n f.pair).cdga.cx rfl
    (fun i q => (pullPlus_isIso p (cut m) n f.pair i q).component_bijective)

structure Factors (f : Map n L L') (k : Map n L U) (g : Map n U L') : Prop where
  left : g.left.comp k.left = f.left
  right : g.right.comp k.right = f.right

lemma Factors.ground {f : Map n L L'} {k : Map n L U} {g : Map n U L'} (w : Factors f k g) :
    g.ground ≫ k.ground = f.ground :=
  Arrow.hom_ext _ _
    ((Sp.map_comp _ _).symm.trans (congrArg Sp.map w.left))
    ((Sp.map_comp _ _).symm.trans (congrArg Sp.map w.right))

lemma factor_affine {P} (a : P ⟶ L.ground) (ha : PairAffine P) (hfp : pairFP a)
    (b : L'.ground ⟶ P) (e : b ≫ a = f.ground) :
    ∃ (s : Finset L'.A) (t : Finset L'.R), ∀ {U} (k : Map n L U) (g : Map n U L'),
      Factors f k g → Holds s g.left → Holds t g.right → ∃ j, j ≫ a = k.ground := by
  obtain ⟨hl, hr⟩ := (pairFP_iff a).mp hfp
  cases ha
  change IsFP (Y := Sp L.A) a.left at hl
  change IsFP (Y := Sp L.R) a.right at hr
  obtain ⟨s, hs⟩ := lift_affine (A := L.A) (B := L'.A) a.left b.left
  obtain ⟨t, ht⟩ := lift_affine (A := L.R) (B := L'.R) a.right b.right
  refine ⟨s, t, fun {U} k g w h1 h2 => ?_⟩
  have el : b.left ≫ a.left = Sp.map g.left ≫ Sp.map k.left :=
    congrArg Arrow.Hom.left (e.trans w.ground.symm)
  have er : b.right ≫ a.right = Sp.map g.right ≫ Sp.map k.right :=
    congrArg Arrow.Hom.right (e.trans w.ground.symm)
  obtain ⟨i, hi⟩ := hs k.left g.left h1 el
  obtain ⟨j, hj⟩ := ht k.right g.right h2 er
  have w' : i ≫ P.hom = U.ground.hom ≫ j := by
    have gu : Sp.map g.left ≫ U.ground.hom = L'.ground.hom ≫ Sp.map g.right :=
      Arrow.w g.ground
    apply cancel h1.inj
    erw [← Category.assoc, ← Category.assoc (Sp.map g.left) U.ground.hom j, gu, hi, Arrow.w,
      Category.assoc, hj]
  have ei : i ≫ a.left = Sp.map k.left := cancel (X := Sp L.A) h1.inj (by
    erw [← Category.assoc, hi, el])
  have ej : j ≫ a.right = Sp.map k.right := cancel (X := Sp L.R) h2.inj (by
    erw [← Category.assoc, hj, er])
  exact ⟨⟨i, j, w'⟩, Arrow.hom_ext _ _ ei ej⟩

lemma kill_witness [ValCellDescent.{0, 0, 0}] (x : L.values m n) (h : f.pull m x = 0) :
    ∃ (s : Finset L'.A) (t : Finset L'.R), ∀ {U} (k : Map n L U) (g : Map n U L'),
      Factors f k g → Holds s g.left → Holds t g.right → L.Killed m n x k.ground := by
  obtain ⟨P, a, b, ha, hfp, e, hkill⟩ := ValCellDescent.descends L.affine L'.affine L.qcqs
    (L.bounded m n) ((f.killed_iff m x).mpr h)
  obtain ⟨s, t, hst⟩ := f.factor_affine a ha hfp b e
  refine ⟨s, t, fun {U} k g w h1 h2 => ?_⟩
  obtain ⟨j, hj⟩ := hst k g w h1 h2
  rw [← hj]; exact hkill.precomp j

lemma Factors.kill {f : Map n L L'} {k : Map n L U} {g : Map n U L'} (w : Factors f k g)
    {x : L.values m n} (h : L.Killed m n x k.ground) :
    f.pull m x = 0 := by
  rw [← f.killed_iff, ← w.ground]
  exact KilledOver.precomp h g.ground

end Map

abbrev Et (L : Lens S p d) (n : ℕ) := (S.atPt L.x).Het (ZMod (p^n)) S.r

namespace Map
variable {L' : Lens S p d} (f : Map n L L')

abbrev et : L.Et n →ₗ[ZMod (p^n)] L'.Et n :=
  Rel.pull S f.left f.x

lemma et_witness [EtCellContinuous.{0}] (x : L'.Et n) :
    ∃ s : Finset L'.A, ∀ {U} (k : Map n L U) (g : Map n U L'),
      Factors f k g → Holds s g.left → ∃ z, g.et z = x := by
  obtain ⟨s, hs⟩ := represented (S.isCart_change f.left f.x) x
  refine ⟨s, fun {U} k g w hg => hs k.left g.left (S.change k.left k.x)
    (S.change g.left g.x) hg (by rw [← Sp.map_comp, w.left]) ?_⟩
  rw [← Cell.Along.comp'_base _ _ _ (Sp.map_comp _ _).symm, S.change_change]
  have hw := w.left
  cases f
  cases hw
  rfl

end Map

/-! ### Étale traces of finite period values -/

variable (L n)

abbrev finiteEt : L.Et n ≃ₗ[ZMod (p^n)] S.markCell.HEX (left L.pair) (ZMod (p^n)) S.r :=
  S.markCell.mapEX L.fiber (SFT.forget _) _ _

def trace (a : L.coeff m n) (x : L.Et n) : L.values m n :=
  ét p (cut m) n L.base S.markCell S.r (a • S.markCell.coeffEX (left L.pair) S.r
    (PD.zmod p L.R (cut m).len n) (L.finiteEt n x))

lemma period_tmul (a : L.coeff m ⊤) (β : L.EtZ) :
    L.period m n (a ⊗ₜ[ℤ_[p]] β) = L.trace m n (PD.proj n a) (β n) := by
  rw [period_apply, diagram, LinearEquiv.baseChange_tmul, PM.period_tmul]
  rfl

namespace Map
variable {L n} {L' : Lens S p d} (f : Map n L L')

lemma finiteEt_et (x) :
    L'.finiteEt n (f.et x) =
      S.markCell.natEX _ _ (leftMap f.pair) (L.finiteEt n x) :=
  Cell.Along.mapEX_pullHet_cartAlong _ _ S.markCell f.cart x

abbrev coeff : L.coeff m n →+* L'.coeff m n :=
  PD.map p (cut m).len n f.right

lemma pull_trace (a : L.coeff m n) (x : L.Et n) :
    f.pull m (L.trace m n a x) = L'.trace m n (f.coeff m a) (f.et x) := by
  have e : (f.coeff m).toAddMonoidHom.comp (PD.zmod p L.R (cut m).len n).toAddMonoidHom =
      (PD.zmod p L'.R (cut m).len n).toAddMonoidHom :=
    congrArg RingHom.toAddMonoidHom
      (Subsingleton.elim ((f.coeff m).comp (PD.zmod p L.R (cut m).len n)) _)
  change (pullPlus _ _ _ _).hcell S.markCell S.r _ = _
  rw [trace, trace, pull_ét _ _ _ _ _ _ _ f.base, map_smul, ← Cell.coeffEX_apply,
    LinearMap.map_smulₛₗ, Cell.coeffEX_apply, Cell.coeffEX_apply, Cell.coeffEX_apply,
    ← Cell.postEX_natEX, ← Cell.postEX_comp_apply, e, finiteEt_et]

end Map
end Lens

/-! ### Spreading to patches -/

open Filter
variable {I : Type} [Fintype I] [DecidableEq I] {K : TraceKit S.base.line S.a}
  {T : BaseTransport S I K} {P Q : Planet S K p} {H : Atlas P.v} {U U' : Patch P.v} {n : ℕ}

structure Window (P : Planet S K p) (H : Atlas P.v) (n : ℕ) (d : Side)
    (U : Patch P.v) : Prop where
  e : OpenAt P H U n
  z : P.z d ∈ U.R

lemma eventually_window (h : P ∈ cap d) (H : Atlas P.v) (n : ℕ) :
    ∀ᶠ U in atTop, Window P H n d U := by
  filter_upwards [eventually_openAt P H n, Patch.eventually_R (show P.z d ∈ P.V from h)]
    with U e z using ⟨e, z⟩

namespace Window

variable (w : Window P H n d U)

abbrev lens : Lens S p d where
  A := H.A U
  R := U.R
  incl := H.map U
  x := w.e.x
  onPt := w.e.onPt
  zs := P.patchZ w.z
  z := H.map U ((P.patchZ w.z).z 0)
  locates := w.e.locates w.z
  begins := rfl

include w in
lemma mono (h : U ≤ U') : Window P H n d U' := ⟨w.e.step h, Patch.mono h w.z⟩

abbrev step (h : U ≤ U') : Lens.Map n w.lens (w.mono h).lens :=
  ⟨H.step h, Patch.step h, rfl, rfl, rfl⟩

abbrev finish (h : P ∈ cap d) : Lens.Map n w.lens (P.lens h) :=
  ⟨H.final U, U.final, rfl, rfl, rfl⟩

abbrev shine (r : Ray T w.e Q) (h : Q ∈ cap d) : Lens.Map n w.lens (Q.lens h) :=
  ⟨r.left, r.right, r.sq, r.map_x, r.map_patchZ w.z h⟩

lemma finish_step (k : U ≤ U') (h : P ∈ cap d) :
    (w.finish h).Factors (w.step k) ((w.mono k).finish h) := ⟨rfl, rfl⟩

lemma shine_step (k : U ≤ U') (r : Ray T (w.mono k).e Q) (h : Q ∈ cap d) :
    (w.shine (r.restrict w.e k) h).Factors (w.step k) ((w.mono k).shine r h) :=
  ⟨rfl, rfl⟩

lemma eventually_left (H : Atlas P.v) (s : Finset P.field) :
    ∀ᶠ U in atTop, Holds s (H.final U) := by
  filter_upwards [(eventually_all_finset s).mpr (fun x _ => H.eventually_A x)] with U h
  exact ⟨H.injective_final, fun x hx => ⟨⟨x, h x hx⟩, rfl⟩⟩

lemma eventually_right (s : Finset P.V) :
    ∀ᶠ U : Patch P.v in atTop, Holds s U.final := by
  filter_upwards [(eventually_all_finset s).mpr (fun x _ => Patch.eventually_R x.property)]
    with U h
  exact ⟨Patch.injective_final, fun x hx => ⟨⟨x, h x hx⟩, rfl⟩⟩

lemma eventually_et [EtCellContinuous.{0}] (h : P ∈ cap d) (H : Atlas P.v)
    (x : (P.lens h).Et n) :
    ∀ᶠ U in atTop, ∀ w : Window P H n d U, ∃ z, (w.finish h).et z = x := by
  obtain ⟨U, w⟩ := (eventually_window h H n).exists
  obtain ⟨s, hs⟩ := (w.finish h).et_witness x
  filter_upwards [eventually_ge_atTop U, eventually_left H s] with V k hg r using
    hs (w.step k) (r.finish h) (w.finish_step k h) hg

variable (T)

/-- A class dying at the planet will also die at any specialization
from a sufficiently small patch. -/
lemma dies [ValCellDescent.{0, 0, 0}] (m : ℕ) (h : P ∈ cap d)
    (x : w.lens.values m n) (hx : (w.finish h).pull m x = 0) :
    ∃ U', ∃ k : U ≤ U', ∀ (Q : Planet S K p) (hq : Q ∈ cap d)
      (r : Ray T (w.mono k).e Q),
      (w.shine (r.restrict w.e k) hq).pull m x = 0 := by
  obtain ⟨s, t, a⟩ := (w.finish h).kill_witness m x hx
  obtain ⟨V, k, l, r⟩ := ((eventually_ge_atTop U).and ((eventually_left H s).and
    (eventually_right t))).exists
  exact ⟨V, k, fun Q hq z => (w.shine_step k z hq).kill m
    (a _ _ (w.finish_step k h) l r)⟩

variable (m : ℕ) (i : I)

/-- A window class paired with a forecast for its i-th period
coordinate (at every specialization). -/
def Tracks (x : w.lens.values m n) (a : w.lens.coeff m n) : Prop :=
  ∀ (Q : Planet S K p) (hq : Q ∈ cap d) (r : Ray T w.e Q),
    ∃ z,
      (w.shine r hq).pull m x = (Q.lens hq).period m n z ∧
      (w.shine r hq).coeff m a = PD.proj n (coord T Q i z)

lemma tracks_zero : w.Tracks T m i 0 0 :=
  fun _ _ _ => ⟨0, by rw [map_zero, map_zero], by rw [map_zero, map_zero, map_zero]⟩

variable {T w m i} in
lemma Tracks.add {x y} {a b} (hx : w.Tracks T m i x a) (hy : w.Tracks T m i y b) :
    w.Tracks T m i (x+y) (a+b) := by
  intro Q h r
  obtain ⟨z, hz, cz⟩ := hx Q h r
  obtain ⟨z', hz', cz'⟩ := hy Q h r
  exact ⟨z+z', by rw [map_add, map_add, hz, hz'], by rw [map_add, map_add, map_add, cz, cz']⟩

lemma tracks_trace (h : P ∈ cap d) (a : w.lens.coeff m n)
    (β : (P.lens h).EtZ) (x : w.lens.Et n) (hx : (w.finish h).et x = β n) :
    w.Tracks T m i (w.lens.trace m n a x)
      (a * algebraMap ℤ_[p] _ (T.coord p P.g β i)) := by
  intro Q hq r
  obtain ⟨γ, cγ, hγ⟩ := r.tors β x hx
  change (w.shine r hq).et x = γ n at hγ
  obtain ⟨b, hb⟩ := PD.proj_surj n ((w.shine r hq).coeff m a)
  refine ⟨b ⊗ₜ[ℤ_[p]] γ, ?_, ?_⟩
  · rw [Lens.Map.pull_trace, Lens.period_tmul, hγ, hb]
  · rw [map_mul, coord_tmul, map_mul, hb, cγ]
    congr 1
    exact (PD.whole ..).zp_ext (((w.shine r hq).coeff m).comp (algebraMap _ _))
      ((PD.proj n).comp (algebraMap _ _)) _

/-- Spread any period tensor as a class on the window which tracks
the coordinate. -/
lemma spread [EtCellContinuous.{0}] (h : P ∈ cap d) (H : Atlas P.v)
    (z : (P.lens h).tensors m) :
    ∀ᶠ U in atTop, ∀ w : Window P H n d U,
      ∃ x a, w.Tracks T m i x a ∧
        (w.finish h).pull m x = (P.lens h).period m n z := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    filter_upwards [hz, hz'] with U u v w
    obtain ⟨x, a, tx, cx⟩ := u w
    obtain ⟨y, b, ty, cy⟩ := v w
    exact ⟨x+y, a+b, tx.add ty, by rw [map_add, map_add, cx, cy]⟩
  | tmul b β =>
    filter_upwards [eventually_et h H (β n), Patch.extend_period (PD.proj n b)] with U u v w
    obtain ⟨x, hx⟩ := u w
    obtain ⟨a, ha⟩ := v
    refine ⟨_, _, w.tracks_trace T m i h a β x hx, ?_⟩
    change (w.finish h).coeff m a = _ at ha
    rw [Lens.Map.pull_trace, Lens.period_tmul, hx, ha]

variable [Primitive.{0, 0}]

lemma proj_coord (h : P ∈ cap d) (x y : (P.lens h).tensors m)
    (e : (P.lens h).period m n x = (P.lens h).period m n y) :
    PD.proj n (coord T P i x) = PD.proj n (coord T P i y) := by
  obtain ⟨z, hz⟩ := (P.sound m h).kernel n e
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hz, map_nsmul, map_nsmul, nsmul_eq_mul,
    Nat.cast_pow, PD.killed, zero_mul]

end Window

variable (T) [Primitive.{0, 0}] [EtCellContinuous.{0}] [ValCellDescent.{0, 0, 0}]

theorem basin_bright (D : ChartModel S p (chart S d)) (m : ℕ) :
    (basin K D m).Bright T := by
  intro y i P h H n
  obtain ⟨U, w, hw⟩ := ((eventually_window h H n).and
    (Window.spread T m i h H (basin K D m P h y))).exists
  obtain ⟨x, a, tx, hx⟩ := hw w
  rw [basin_period] at hx
  obtain ⟨V, k, hk⟩ := w.dies T m h (x-w.lens.eval D m n y)
    (by rw [map_sub, hx, Lens.Map.pull_eval, sub_self])
  refine ⟨V, (w.mono k).e, PD.map p m n (Patch.step k) a, ?_⟩
  intro Q hq r
  obtain ⟨z, hz, cz⟩ := tx Q hq (r.restrict w.e k)
  rw [← PD.map_comp]
  refine cz.trans (Window.proj_coord T m i hq z (basin K D m Q hq y) ?_)
  have hd := hk Q hq r
  rw [map_sub, hz, Lens.Map.pull_eval, sub_eq_zero] at hd
  rw [hd, basin_period]

end OAI.NumberTheory.Transcendence.Deep.Rel
