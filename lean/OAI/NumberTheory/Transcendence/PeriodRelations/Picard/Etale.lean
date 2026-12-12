module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Support
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Kummer
public import OAI.NumberTheory.Transcendence.Deep.Et.Zar
public import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps

public import OAI.NumberTheory.Transcendence.Geo.An.Etale
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn

/-!
# First Chern in étale cohomology

Kummer definition, functoriality, formula with support, Artin compatibility.
Any scheme (equipped with a Kummer root z). Conventions as for complex c₁:
we take the frame cocycle (here pulled from the Zariski site), then
apply the negative boundary map.

`KummerRoot.c1 z L`: in H²(X,ℤ/n), trivializing the Tate twist by z.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace PeriodRelations.Picard
open KummerRoot

variable {X Y : Scheme.{0}}

/-! ## The Gm cocycle in étale cohomology -/

/-- Extensionality principle reducing to maps on discontinuous global sections. -/
theorem arrow_ext {S : Site} {T : Site} {A : AbSh S} {B : AbSh T}
    {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ t, f.d0 t = g.d0 t) : f = g := by
  classical
  refine AbSh.Arrow.ext_apply hb ?_
  intro p h x
  let t : A.D0 := Pi.single (f.base p) x
  have hx : t (f.base p) = x := Pi.single_eq_same _ _
  have e {a b} (h : a = b) : h ▸ t a = t b := by subst b; rfl
  rw [← hx, e h]
  exact congrFun (ha t) p

abbrev zarUnits (X : Scheme.{0}) := unitsArr (EtO.zar X)

def frameEtCo (L : X.Line) : (UnitsSh X).D1 := (zarUnits X).d1 (frameCo L)

def frameEt (L : X.Line) : (UnitsSh X).H 1 := (zarUnits X).H 1 (frameClass L)

@[simp] theorem δ1_frameEtCo (L : X.Line) : (UnitsSh X).δ1 (frameEtCo L) = 0 := by
  rw [frameEtCo, AbSh.Arrow.δ1_d1, δ1_frameCo, map_zero]

theorem frameEt_cl (L : X.Line) :
    frameEt L = (UnitsSh X).clLow (frameEtCo L) :=
  AbSh.Arrow.H_clLow _ (δ1_frameCo _)

theorem frameEt_eq {L M : X.Line} (h : L.Isomorphic M) :
    frameEt L = frameEt M := by
  rw [frameEt, frameEt, frameClass_eq_iff.mpr h]

theorem frameEt_mul (L M : X.Line) : frameEt (L * M) = frameEt L + frameEt M := by
  rw [frameEt, frameEt, frameEt, frameClass_mul, map_add]

theorem zarUnits_pull (f : X ⟶ Y) :
    (unitsArrow f).comp (zarUnits Y) =
      (zarUnits X).comp (unitsArr f.map𝒪) := by
  refine arrow_ext (EtSite.zar_naturality f) fun t => ?_
  obtain ⟨u,rfl⟩ := frameZero_surj t
  funext p
  exact Additive.toMul.injective (Units.ext (congrFun (EtO.zar_naturality f u) p))

theorem pull_frameEtCo (f : X ⟶ Y) (L : Y.Line) :
    (unitsArrow f).d1 (frameEtCo L) = frameEtCo (f.lineMap L) := by
  rw [frameEtCo, ← AbSh.Arrow.comp_d1, zarUnits_pull, AbSh.Arrow.comp_d1, frameCo_map]; rfl

theorem pull_frameEt (f : X ⟶ Y) (L : Y.Line) :
    (unitsArrow f).H 1 (frameEt L) = frameEt (f.lineMap L) := by
  rw [frameEt_cl, AbSh.Arrow.H_clLow _ (δ1_frameEtCo _), pull_frameEtCo, frameEt_cl]

end PeriodRelations.Picard

/-! ## étale c₁ -/

namespace KummerRoot
open PeriodRelations.Picard

variable {X Y : Scheme.{0}} {m n : ℕ}

theorem ses (z : On n X) : AbSh.ShortExact z.expSh (powSh X n) where
  inj := z.expSh_injective
  exact := z.expSh_exact
  surj := z.powSh_surjective

/-- First Chern class in étale cohomology, untwisted via z. -/
def c1 (z : On n X) (L : X.Line) : Et.cohom (ZMod n) X 2 :=
  -Constant.switch _ _ _ (z.ses.conn Support.d12 (frameEt L))

theorem c1_eq (z : On n X) {L M : X.Line} (h : L.Isomorphic M) : z.c1 L = z.c1 M := by
  rw [c1, c1, frameEt_eq h]

theorem c1_mul (z : On n X) (L M : X.Line) :
    z.c1 (L * M) = z.c1 L + z.c1 M := by
  rw [c1, c1, c1, frameEt_mul, map_add, map_add, neg_add]

theorem powSh_pull (f : X ⟶ Y) (n) :
    (powSh X n).arrow.comp (unitsArrow f) = (unitsArrow f).comp (powSh Y n).arrow := by
  refine arrow_ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun t => ?_
  change n • (unitsArrow f).d0 t = (unitsArrow f).d0 (n • t)
  exact (map_nsmul ..).symm

theorem pull_c1 (z : On n Y) (L : Y.Line) (f : X ⟶ Y) :
    Et.pullH (ZMod n) f 2 (z.c1 L) = (z.pull f).c1 (f.lineMap L) := by
  rw [c1, c1, map_neg, ← pull_frameEt,
    z.ses.conn_arrow _ (Constant.arrow (EtSite.map f) (.id (ZMod n))) _ _
      (z.expSh_pull f) (powSh_pull f n),
    Constant.switch_arrow, Cx.single.map_id]
  rfl

-- as in post_kummer
theorem post_c1 (z : On n X) (L : X.Line)
    (z' : On m X) (g : ZMod n →+ ZMod m)
    (d : ℕ) (hd : m * d = n) (hg : ∀ a, z'.exp (g a) = z.exp a ^ d) :
    (Et.post X g).H 2 (z.c1 L) = z'.c1 L := by
  have e : z'.expSh.comp (AbSh.Hom.const _ g) = (powSh X d).comp z.expSh := by
    refine AbSh.Hom.ext (funext fun x => AddMonoidHom.ext fun a => ?_)
    change unitD0 (z'.exp (g a)) x = d • unitD0 (z.exp a) x
    rw [hg, unitD0_pow]
    rfl
  have e' : (powSh X m).comp (powSh X d) = (AbSh.Hom.id _).comp (powSh X n) := by
    refine AbSh.Hom.ext (funext fun x => AddMonoidHom.ext fun a => ?_)
    change m • d • a = n • a
    rw [← mul_smul, hd]
  have h := z.ses.conn_natural z'.ses _ _ _ e e' Support.d12 (frameEt L)
  rw [AbSh.Hom.id_H, AddMonoidHom.id_apply, ← AbSh.Hom.arrow_H] at h
  rw [c1, c1, map_neg, h, Et.post, ← CxSh.Hom.rg_arrow]
  exact congrArg Neg.neg (Constant.switch_arrow (.id _) _ _ _).symm

theorem c1_lower (z : On n X) (L : X.Line) (h : m ∣ n) :
    (z.lower h).c1 L =
      (Et.post X (ZMod.castHom h (ZMod m)).toAddMonoidHom).H 2 (z.c1 L) :=
  (z.post_c1 L _ _ _ (Nat.mul_div_cancel' h) (z.exp_lower h)).symm

theorem c1_twist (z : On n X) (L : X.Line) (a : (ZMod n)ˣ) :
    (z.twist a).c1 L = (↑(a⁻¹) : ZMod n) • z.c1 L := by
  rw [← Cx.smulMap_H_apply, ← Et.post_smul]
  refine (z.post_c1 L _ _ _ (Nat.mul_one n) (fun b => ?_)).symm
  change (z.twist a).exp (↑(a⁻¹) * b) = _
  rw [pow_one, exp_twist, mul_comm _ (a : ZMod n), ← mul_assoc, Units.mul_inv, one_mul]

/-! ## Formula in relative cohomology -/

open Support

private theorem low_into {P : Site} {M : Type} [AddCommGroup M] (z : (AbSh.const P M).D1) :
    AbSh.constantE1 P M ((into M P).f 1 (mk1 z)) = z := by
  rw [AbSh.constantE1, into,
    ((AbSh.const P M).asSingle 0).low1_hom _ _ (.id _) (by rfl),
    AbSh.Hom.id_d1, mk1, AddEquiv.apply_symm_apply]

theorem kummer_conn (z : On n X) (u : Γ(X, ⊤)ˣ) :
    z.kummer u =
      -(into (ZMod n) (EtSite X)).H 1 (z.ses.conn d01 (cl0 (unitD0 u))) := by
  obtain ⟨k,hk⟩ := z.exists_hasKummer u
  have h : z.ses.conn d01 (cl0 (unitD0 u)) = (Const n X).clLow (-k) := by
    have e := z.ses.conn_connecting
      (Sheets.mkGlobal _ (unitD0 u) (unitD0_global _)) (-k) hk
    rw [AbSh.hZero_eq_cl_low0] at e
    exact e
  have hc : (cochains (Const n X)).Cycle (mk1 k) := by
    rw [((Const n X).asSingle 0).cycle_iff_low1 d01, mk1, AddEquiv.apply_symm_apply]
    exact hk.cycle
  rw [h, AbSh.clLow, map_neg, Cx.cl_neg hc, map_neg, neg_neg, Cx.Hom.H_cl _ hc]
  refine ((z.hasKummer_iff_kummer ..).mp ?_).2.symm
  rw [low_into]
  exact hk

def row (z : On n X) : Row (ZMod n) where
  site := EtSite X
  B := UnitsSh X
  C := UnitsSh X
  i := z.expSh
  g := powSh X n
  ses := z.ses

def rowMap (z : On n Y) (f : X ⟶ Y) (z' : On n X) (e : z.pull f = z') :
    z.row.Map z'.row where
  base := EtSite.map f
  b := unitsArrow f
  c := unitsArrow f
  sqLeft := by subst z'; exact (z.expSh_pull f).symm
  sqRight := (powSh_pull f n).symm

def zeroEt (u : X.Rawˣ) := (zarUnits X).d0 (frameZero _ u)

theorem zeroEt_frame (j : X ⟶ Y) (L : Y.Line) (u : X.Rawˣ) (h : (j.lineMap L).Reg u.val) :
    (unitsArrow j).d1 (frameEtCo L) = (UnitsSh X).δ0 (zeroEt u) := by
  have e : X.𝒪.unitsAb.δ0 (frameZero _ u) = frameCo (j.lineMap L) :=
    funext fun x => frame_criterion.mp (h x)
  rw [pull_frameEtCo, frameEtCo, zeroEt, AbSh.Arrow.δ0_d0, e]

variable {U V : Scheme.{0}}

theorem zeroEt_ratio (f : V ⟶ U) (g : V ⟶ Y) (u : U.Rawˣ) (v : Y.Rawˣ) (r : Γ(V, ⊤)ˣ)
    (h : f.rawMap u = V.rawOf ⊤ r * g.rawMap v) :
    (unitsArrow f).d0 (zeroEt u) - (unitsArrow g).d0 (zeroEt v) = unitD0 r := by
  rw [sub_eq_iff_eq_add, zeroEt, zeroEt, ← AbSh.Arrow.comp_d0, ← AbSh.Arrow.comp_d0,
    zarUnits_pull, zarUnits_pull]
  funext (x : V.GeomPt)
  apply Additive.toMul.injective
  apply Units.ext
  change x.ofOs (f.rawMap u x.center) = x.germ r * x.ofOs (g.rawMap v x.center)
  rw [h, Pi.mul_apply, V.rawOf_apply _ (U := ⊤) trivial, map_mul, x.ofOs_germOs_top]

theorem unitsArrow_comp (f : U ⟶ X) (g : X ⟶ Y) :
    unitsArrow (f ≫ g) = (unitsArrow f).comp (unitsArrow g) :=
  arrow_ext (EtSite.map_comp f g) (unitsArrow_comp_d0 f g)

open Cx

theorem pull_sq (n) (j : U ⟶ X) (i : V ⟶ Y)
    (a : Y ⟶ X) (b : V ⟶ U) (w : i ≫ a = b ≫ j) :
    (Et.pull (ZMod n) i).comp (Et.pull (ZMod n) a) =
      (Et.pull (ZMod n) b).comp (Et.pull (ZMod n) j) := by
  rw [← Et.pull_comp, ← Et.pull_comp, w]

def c1Rel (z : On n X) (j : U ⟶ X) (L : X.Line) (u : U.Rawˣ) :
    (fiber (Et.pull (ZMod n) j)).H 2 :=
  (z.rowMap j _ rfl).supported (frameEtCo L) (zeroEt u)

theorem π_c1Rel (z : On n X) (j : U ⟶ X) (L : X.Line) (u : U.Rawˣ)
    (hu : (j.lineMap L).Reg u.val) :
    (fiber.π _).H 2 (z.c1Rel j L u) = z.c1 L := by
  rw [c1, frameEt_cl]
  exact (z.rowMap j _ rfl).π_supported (δ1_frameEtCo L) (zeroEt_frame _ _ _ hu)

theorem pull_c1Rel (z : On n X) (j : U ⟶ X) (L : X.Line) (u : U.Rawˣ)
    (hu : (j.lineMap L).Reg u.val)
    (i : V ⟶ Y) (a : Y ⟶ X) (b : V ⟶ U) (w : i ≫ a = b ≫ j)
    (v : Y.Rawˣ) (hv : (a.lineMap L).Reg v.val)
    (r : Γ(V, ⊤)ˣ) (hr : b.rawMap u = V.rawOf ⊤ r * i.rawMap v) :
    (fiber.map _ _ (pull_sq n j i a b w)).H 2 (z.c1Rel j L u) =
      fiber.δ (Et.pull (ZMod n) i) (by decide : (1:ℤ) + 1 = 2)
        ((z.pull (i ≫ a)).kummer r) := by
  have wg : (EtSite.map a).comp (EtSite.map i) = (EtSite.map j).comp (EtSite.map b) := by
    rw [← EtSite.map_comp, ← EtSite.map_comp, w]
  have wc : (unitsArrow i).comp (unitsArrow a) = (unitsArrow b).comp (unitsArrow j) := by
    rw [← unitsArrow_comp, ← unitsArrow_comp, w]
  rw [kummer_conn, ← zeroEt_ratio b i u v r hr]
  exact (z.rowMap j _ rfl).pull_supported
    ((z.pull a).rowMap i (z.pull (i ≫ a)) rfl) (z.rowMap a _ rfl)
    ((z.pull j).rowMap b _ (by rw [w, pull_comp]))
    wg wc wc (pull_sq n j i a b w)
    (δ1_frameEtCo L) (zeroEt_frame _ _ _ hu) (zeroEt v) (zeroEt_frame _ _ _ hv)

end KummerRoot

namespace PeriodRelations.Picard

namespace EtArch
open Arch Analytic

/-! ## The étale structure sheaf maps to the holomorphic structure sheaf -/

variable [EtaleAnFacts] {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ)

abbrev p := rel X.π s
abbrev R := (p X s).pullRing (EtO X.X)

abbrev v (x : X.pt s) : R X s x →+* ℂ := (toGeomPt x.val).val

theorem v_hol (x : X.pt s) (r : (R X s).Raw)
    (hr : (R X s).RegAt x r) : HolAt (fun y => v X s y (r y)) x := by
  obtain ⟨W,hx,h⟩ := hr
  obtain ⟨(D : TopologicalSpace.Opens (X.pt s)), ⟨hxD⟩, _, _, (U : X.X.EtChart), u, a, e⟩ :=
    h x ⟨hx⟩
  obtain ⟨a, rfl⟩ := (EtO.secEquiv U).surjective a
  let g (y : D) : U.left.pt ℂ := ⟨(u y ⟨y.2⟩).hom⟩
  have hg : Continuous g := u.good
  have gf : U.hom.pt ∘ g = (fun y : D => y.val.val) :=
    funext fun y => Scheme.pt.ext (u _ ⟨y.2⟩).fac
  let x' : D := ⟨x,hxD⟩
  have hhol : HolAt g x' :=
    ((U.hom.holIsoAt_pt (g x')).holImmersionAt.regAt_comp_iff hg.continuousAt).mp
      (by rw [gf]; exact regAt_subtype_val.comp regAt_subtype_val)
  apply (HolIsoAt.subtype_val (p := x') (D.2.mem_nhds hxD)).regAt_comp_iff.mp
  refine ((Scheme.pt.regAt_evalΓ (g x') a).comp hhol).congr (.of_forall fun y => ?_)
  have e' : (u y ⟨y.2⟩).germ a = r y := congrFun (congrFun e y.val) ⟨y.2⟩
  exact ((u y ⟨y.2⟩).germ_val a).symm.trans (congrArg (v X s y) e')

abbrev onPull := HolSheaf.ofValues (R := R X s) (ContinuousMap.id _) (v X s) (v_hol X s)

def map : RingSh.Map (p X s) (EtO X.X) (HolSheaf (X.pt s)) where
  stalk := (onPull X s).stalk
  good := Sheets.map_of_regAt (Sheets.map_pull_iff.mp (onPull X s).good)

theorem value_map (x) (a) :
    HolRing.value (map X s x a) = v X s x a :=
  HolSheaf.value_ofValues (R := R X s) (ContinuousMap.id _) _ _ _ _

omit [EtaleAnFacts] in
private theorem raw_ext {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [Plots A]
    {F : RingSh (TopSite B)} {f : C(A,B)} (φ : RingSh.Map (TopSite.map f) F (HolSheaf A))
    {g} (ψ : RingSh.Map g F (HolSheaf A)) (e : g = TopSite.map f)
    (h : ∀ x r, HolRing.value (ψ.rawMap r x) = HolRing.value (φ.rawMap r x)) :
    ψ.rawMap = φ.rawMap := by
  subst g
  suffices ψ = φ from congrArg _ this
  refine HolSheaf.map_ext _ _ (fun x a => ?_)
  classical
  let r : F.Raw := Pi.single (f x) a
  have ha : r (f x) = a := Pi.single_eq_same _ _
  rw [← ha]
  exact h x r

theorem zar_square :
    (EtSite.zar X.X).comp (p X s) = TopSite.map (X.π.anSupport s) :=
  TopSite.geom_ext fun x => show (toGeomPt x.val).center = x.val.support from
    congrArg (x.val.hom ·) (Subsingleton.elim _ _)

theorem map_zar (r) :
    (map X s).rawMap ((EtO.zar X.X).rawMap r) = (X.π.anHolMap s).rawMap r := by
  refine DFunLike.congr_fun
    (raw_ext _ ((map X s).comp (EtO.zar X.X)) (zar_square X s) ?_) r
  intro x b
  let g := toGeomPt x.val
  have h : (g.locPoint.map g.val : X.X.pt ℂ) = x.val :=
    Scheme.pt.ext g.val_locMap
  refine (value_map X s x ((EtO.zar X.X).rawMap b g)).trans
    (Eq.trans ?_ (X.π.value_anHolMap x _).symm)
  rw [EtO.zar_rawMap_apply]
  have e (y : X.X.GeomPt) : (y.locPoint.map y.val).eval b = y.val (y.locPoint.eval b) :=
    y.locPoint.eval_map y.val b
  exact (e g).symm.trans
    (congrArg (fun y : X.X.pt ℂ => y.eval b) h)

theorem units_zar :
    (unitsArr (map X s)).comp (zarUnits X.X) = unitsArr (X.π.anHolMap s) := by
  refine arrow_ext (zar_square X s) fun t => ?_
  obtain ⟨u, rfl⟩ := frameZero_surj t
  funext x
  exact Additive.toMul.injective (Units.ext (congrFun (map_zar X s u) x))

theorem units_frame (L : X.X.Line) :
    (unitsArr (map X s)).H 1 (frameEt L) = frameClass (X.holLine s L) := by
  rw [frameEt, ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H, units_zar, frameClass_map]; rfl

/-! ## Analytic Kummer sequence, and comparison with exponential -/

variable {n : ℕ}

/-- z gives a map ℤ/n → holomorphic units. -/
def rootHom (z : KummerRoot.On n X.X) :
    (Constant.sheaf (TopSite (X.pt s)) (ZMod n)).Hom (HolSheaf (X.pt s)).unitsAb where
  app x := ((unitsArr (map X s)).app x).comp (z.expSh.app (p X s x))
  map := Sheets.map_from_const fun a => (unitsArr (map X s)).map.global
    ((p X s).pull_global (KummerRoot.unitD0_global (z.exp a)))

theorem root_et (z : KummerRoot.On n X.X) :
    (rootHom X s z).arrow.comp (Constant.arrow (p X s) (.id (ZMod n))) =
      (unitsArr (map X s)).comp z.expSh.arrow :=
  arrow_ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) (fun _ => rfl)

theorem root_value (z : KummerRoot.On n X.X) (x : X.pt s) :
    HolRing.value (Additive.toMul (α := (HolOs x)ˣ) ((rootHom X s z).app x (1 : ZMod n))).val =
      x.val.evalΓ z.ζ := by
  let g := toGeomPt x.val
  change HolRing.value (map X s x (g.germ (z.exp 1))) = _
  rw [z.exp_one, value_map]
  exact g.val_germ _

def Normal (z : KummerRoot.On n X.X) : Prop :=
  ∀ x : X.pt s, x.val.evalΓ z.ζ = en (n : ℂ)⁻¹

local notation "A" => HolSheaf (X.pt s)
local notation "i" => intHom A
local notation "g" => expHom A

def divide (n : ℕ) : (A).toAbSh.Hom (A).toAbSh where
  app x := show HolOs x →+ HolOs x from {
    toFun := fun b => (n : ℂ)⁻¹ • (b : HolOs x)
    map_zero' := smul_zero _
    map_add' := smul_add _
  }
  map := Sheets.map_of_regAt fun x t ht =>
    (((A).regAt_algebraMap x (n:ℂ)⁻¹).mul ht).congr
      (.of_forall fun y => (Algebra.smul_def (n : ℂ)⁻¹ (show HolOs y from t y)).symm)

abbrev cast (n) := (Int.castRingHom (ZMod n)).toAddMonoidHom

theorem root_one {z : KummerRoot.On n X.X} (h : Normal X s z) (x : X.pt s) :
    (Additive.toMul (α := (HolOs x)ˣ) ((rootHom X s z).app x (1 : ZMod n))).val =
      algebraMap ℂ (HolOs x) (en (n : ℂ)⁻¹) := by
  let r : (A).Raw := fun y =>
    (Additive.toMul (α := (HolOs y)ˣ) ((rootHom X s z).app y (1 : ZMod n))).val
  have hr : (A).RegAt x r :=
    ((rootHom X s z).map.global (Sheets.global_const _ (1 : ZMod n))).regAt x
  change r x = _
  rw [← (HolSheaf.regAt_values hr).2, ← holGerm_const]
  exact holGerm_congr (.of_forall fun y => (root_value X s z y).trans (h y))

theorem root_cast {z : KummerRoot.On n X.X} (h : Normal X s z) :
    (rootHom X s z).comp (AbSh.Hom.const _ (cast n)) =
      ((g).comp (divide X s n)).comp i := by
  refine AbSh.Hom.ext (funext fun x => AddMonoidHom.ext_int ?_)
  change (rootHom X s z).app x (↑(1:ℤ) : ZMod n) =
    stalkExp ((n:ℂ)⁻¹ • (↑(1:ℤ) : HolOs x))
  rw [Int.cast_one, Int.cast_one, Algebra.smul_def, mul_one]
  exact Additive.toMul.injective (Units.ext
    ((root_one X s h x).trans (unary_alg (en_analytic _)).symm))

def power (n : ℕ) : (A).unitsAb.Hom (A).unitsAb := n • AbSh.Hom.id _

variable [NeZero n]

omit [EtaleAnFacts] in
theorem n_divide (x : X.pt s) (a : HolOs x) : n • (show HolOs x from (divide X s n).app x a) = a := by
  change n • (n : ℂ)⁻¹ • (a : HolOs x) = a
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast NeZero.ne n),
    one_smul]

omit [EtaleAnFacts] [NeZero n] in
private theorem chase {B : Type*} {C : Type*} [AddCommGroup B] [AddCommGroup C]
    (ι : ℤ →+ B) (p : B →+ C)
    (hi : Function.Injective ι) (he : Function.Exact ι p) (hp : Function.Surjective p)
    (d : B →+ B) (hd : ∀ a, n • d a = a)
    (m : ZMod n →+ C) (hm : ∀ k : ℤ, m k = p (d (ι k))) :
    Function.Injective m ∧ Function.Exact m (n • ·) ∧ Function.Surjective (n • · : C → C) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨k,rfl⟩ := ZMod.ringHom_surjective (Int.castRingHom (ZMod n)) a
    change m k = 0 at ha
    rw [hm] at ha
    obtain ⟨l,hl⟩ := (he _).mp ha
    have hk : k = n • l := hi (by rw [map_nsmul, hl, hd])
    change (k : ZMod n) = 0
    rw [hk, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  · intro c
    change n • c = 0 ↔ _
    constructor
    · obtain ⟨b,rfl⟩ := hp c
      rw [← map_nsmul, he]
      rintro ⟨k,hk⟩
      exact ⟨k, by rw [hm, hk, map_nsmul, hd]⟩
    · rintro ⟨a,rfl⟩
      rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  · rintro c
    obtain ⟨b,rfl⟩ := hp c
    exact ⟨p (d b), (map_nsmul ..).symm.trans (congrArg p (hd b))⟩

theorem root_ses {z : KummerRoot.On n X.X} (h : Normal X s z) :
    AbSh.ShortExact (rootHom X s z) (power X s n) := by
  have H (x : X.pt s) :=
    chase (B := HolOs x) (C := Additive (HolOs x)ˣ) ((i).app x) ((g).app x)
      ((expExact A).inj x) ((expExact A).exact x) ((expExact A).surj x)
      _ (n_divide X s (n := n) x) ((rootHom X s z).app x)
      (fun k => congrArg (fun a => a.app x k) (root_cast X s h))
  exact ⟨fun x => (H x).1, fun x => (H x).2.1, fun x => (H x).2.2⟩

omit [EtaleAnFacts] in
theorem power_divide :
    (power X s n).comp ((g).comp (divide X s n)) = (AbSh.Hom.id _).comp g := by
  refine AbSh.Hom.ext (funext fun x => DFunLike.ext _ _ fun a => ?_)
  let q : HolOs x →+ Additive (HolOs x)ˣ := (g).app x
  exact (map_nsmul q _ _).symm.trans (congrArg q (n_divide X s x a))

omit [NeZero n] in
theorem power_et :
    (power X s n).arrow.comp (unitsArr (map X s)) =
      (unitsArr (map X s)).comp (KummerRoot.powSh X.X n).arrow :=
  arrow_ext ((Geom.comp_id _).trans (Geom.id_comp _).symm)
    (fun t => (map_nsmul (unitsArr (map X s)).d0 n t).symm)

/-! ## Artin comparison of c₁ -/

abbrev compare (M : Type) [AddCommGroup M] := Constant.arrow (p X s) (.id M)

theorem EB_switch (M : Type) [AddCommGroup M] (j : ℤ) (x) :
    EB X.π s M j (Constant.switch _ _ _ x) =
      abBet _ _ _ ((compare X s M).H j x) := by
  rw [EB_apply, relCompare, dite_eq_left (inferInstance : EtaleAnFacts),
    abBet_apply, compare, Constant.switch_arrow, Cx.single.map_id]

variable [Betti.AnRegular]

theorem EB_c1 {z : KummerRoot.On n X.X} (h : Normal X s z) (L : X.X.Line) :
    EB X.π s _ 2 (z.c1 L) =
      (Betti.post _ (cast n)).H 2 (X.c1 s L) := by
  have hh := (expExact A).conn_natural (root_ses X s h) _ _ _
    (root_cast X s h) (power_divide X s) Support.d12 (frameClass (X.holLine s L))
  rw [AbSh.Hom.id_H, AddMonoidHom.id_apply] at hh
  have he := z.ses.conn_arrow (root_ses X s h) (compare X s _) _ _
    (root_et X s z) (power_et X s) Support.d12 (frameEt L)
  rw [KummerRoot.c1, map_neg, EB_switch, ← he, units_frame, hh]
  rw [← map_neg, ← map_neg, ← AbSh.Hom.arrow_H]
  exact abBet_post _ _ (cast n) (Betti.AnRegular.regular X s) (c1Ab (X.holLine s L))

end EtArch

end PeriodRelations.Picard

namespace KummerRoot
open PeriodRelations.Picard

variable {R : Type} [CommRing R] {n : ℕ}

theorem normal_standard (z : KummerRoot n R) (X : SchFT R) (s : (Sp R).pt ℂ)
    (hz : s.toRingHom z.ζ = Complex.exp (2 * Real.pi * Complex.I / n)) :
    EtArch.Normal X s (z.sp.pull X.π) := by
  intro x
  rw [ζ_pull, ζ_sp, ← Scheme.pt.evalΓ_pt, x.property, Scheme.pt.evalΓ_global, hz,
    div_eq_inv_mul]
  rfl

theorem EB_c1 [EtaleAnFacts] [Betti.AnRegular]
    (z : KummerRoot n R) (X : SchFT R) (s : (Sp R).pt ℂ)
    (hz : s.toRingHom z.ζ = Complex.exp (2 * Real.pi * Complex.I / n))
    (L : X.X.Line) :
    Arch.EB X.π s _ 2 ((z.sp.pull X.π).c1 L) =
      (Betti.post _ (Int.castRingHom (ZMod n)).toAddMonoidHom).H 2 (X.c1 s L) := by
  have := (z.map s.toRingHom).neZero
  exact EtArch.EB_c1 X s (z.normal_standard X s hz) L

end KummerRoot
end OAI.NumberTheory.Transcendence
