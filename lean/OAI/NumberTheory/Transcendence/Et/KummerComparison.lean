module

public import OAI.NumberTheory.Transcendence.Et.AbelianComparison
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Kummer

/-!
# Kummer convention, in Mathlib's étale site

We corroborate the explicit (negative-differential) convention for
the Kummer class: with our canonical comparison, the classes
`KummerRoot.kummer` go to the **negatives** of the boundaries in
terms of Mathlib's SES Ext class.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.EtID

open AlgebraicGeometry CategoryTheory Abelian Opposite

variable {X : Scheme.{0}} {n : ℕ}

@[expose] public section

/-- Specification of Kummer classes as Mathlib boundary classes,
up to sign. A Kummer short exact sequence in Mathlib abelian sheaves
(representatives are immaterial: we specify explicitly the values
on sections, respectively generators). For the assumed primitive
root of unity with n invertible, see `KummerRoot.On`. -/
structure KummerComparison (s : Representatives) (a : Absolute s)
    (z : KummerRoot.On n X) where
  G : Ab X
  sec (U : X.Etale) : Additive Γ(U.left, ⊤)ˣ ≃+ G.obj.obj (op U)
  res {U V : X.Etale} (f : U ⟶ V) (r : Γ(V.left, ⊤)ˣ) :
    G.obj.map f.op (sec V (.ofMul r)) = sec U (.ofMul (f.left.unitMap r))
  i : s.C X (ZMod n) ⟶ G
  pow : G ⟶ G
  exp_sec (U : X.Etale) (b : ZMod n) :
    ((s.iso X (ZMod n)).hom ≫ i).hom.app (op U)
        (generator X (small (ZMod n)) (op U) ⟨b⟩) =
      sec U (.ofMul (U.hom.unitMap (z.exp b)))
  pow_sec (U : X.Etale) (r : Γ(U.left, ⊤)ˣ) :
    pow.hom.app (op U) (sec U (.ofMul r)) = sec U (.ofMul (r ^ n))
  zero : i ≫ pow = 0
  ses : (ShortComplex.mk i pow zero).ShortExact
  unit (u : Γ(X, ⊤)ˣ) : (const X).obj (small ℤ) ⟶ G
  one (u : Γ(X, ⊤)ˣ) (U : X.Etale) :
    (unit u).hom.app (op U) (generator X (small ℤ) (op U) ⟨1⟩) =
      sec U (.ofMul (U.hom.unitMap u))
  neg (u : Γ(X, ⊤)ˣ) :
    a.iso X (ZMod n) 1 (z.kummer u) =
      - ((Ext.mk₀ (unit u)).comp ses.extClass rfl)

open scoped ToposInterop

lemma send_good {A : (EtSite X).pt → Type*} {a : Sheets A} {U : X.Etale}
    (s : (EtSite X).Fam A ((importChart X).obj U)) :
    ((send X).pullSheets a).Good (U := U) s ↔ a.Good s := by
  let fw {V : X.Etale} {t : (EtSite X).Fam A ((importChart X).obj V)}
      (h : a.Good t) : ((send X).pullSheets a).Good (U := V) t :=
    (send X).pull_good (U := (importChart X).obj V) ((site X).chart_good_id V) h
  let back := (recv X).pullSheets ((send X).pullSheets a)
  have id : a.Map back (fun _ x => x) := fun W _ h =>
    (recv X).pull_good (U := (exportChart X).obj W) ((EtSite X).chart_good_id W)
      (fw (V := (exportChart X).obj W) h)
  exact ⟨fun h => id.reflect (fun _ => Function.injective_id)
    ((recv X).pull_good (U := U) ((EtSite X).chart_good_id _) h), fw⟩

/-- On chart sections, `equivAb` is the identity up to this tautological
isomorphism. -/
def chartSec (A : Native X) (U : X.Etale) :
    A.sheets.Sec ((importChart X).obj U) ≃+ ((E X).obj A).obj.obj (op U) where
  toFun s := Sheets.mkSec _ s.app ((send_good _).mpr s.good)
  invFun s := Sheets.mkSec _ s.app ((send_good _).mp s.good)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end

namespace KProof
open KummerRoot
open scoped ToposInterop

attribute [local instance] sheafify

@[implicit_reducible]
def Units (X : Scheme.{0}) : Native X where
  stalk p := AddCommGrpCat.of (ULift ((UnitsSh X).stalk p))
  sheets := (UnitsSh X).sheets.reindex (fun _ => Equiv.ulift.symm)
  additive := {
    zero := (UnitsSh X).sheets.good_zero
    add := fun _ _ _ => Sheets.Good.add (a := (UnitsSh X).sheets)
    neg := fun _ _ => Sheets.Good.neg (a := (UnitsSh X).sheets) }

def up : (UnitsSh X).Hom (Units X) where
  app _ := AddEquiv.ulift.symm.toAddMonoidHom
  map _ _ h := by exact h

def down : (Units X).Hom (UnitsSh X) where
  app _ := AddEquiv.ulift.toAddMonoidHom
  map _ _ h := by exact h

def upSec (V : X.EtChart) :
    (UnitsSh X).sheets.Sec V ≃+ (Units X).sheets.Sec V where
  toFun := up.onSection ((EtSite X).yon V)
  invFun := down.onSection ((EtSite X).yon V)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := map_add _

def sec0 (V : X.EtChart) : Additive Γ(V.left, ⊤)ˣ ≃+ (UnitsSh X).sheets.Sec V :=
  (MulEquiv.toAdditive (_root_.Units.mapEquiv (EtO.secEquiv V).toMulEquiv)).trans
    ((EtO X).unitsAbOver ((EtSite X).chart V))

abbrev sheaf (X : Scheme.{0}) := (E X).obj (Units X)

def sec (U : X.Etale) : Additive Γ(U.left, ⊤)ˣ ≃+ (sheaf X).obj.obj (op U) :=
  (sec0 ((importChart X).obj U)).trans ((upSec _).trans (chartSec (Units X) U))

lemma sec_res {U V : X.Etale} (f : U ⟶ V) (r : Γ(V.left, ⊤)ˣ) :
    (sheaf X).obj.map f.op (sec V (.ofMul r)) = sec U (.ofMul (f.left.unitMap r)) :=
  germ_ext (Units X) (op U) _ _ fun p t =>
    congrArg (fun x : p.Oˣ => up.app p (.ofMul x))
      (_root_.Units.ext (t.germ_res ((importChart X).map f) r.val))

lemma sec_unit (U : X.Etale) (u : Γ(X, ⊤)ˣ) (p) (t) :
    germ (Units X) (op U) (sec U (.ofMul (U.hom.unitMap u))) p t =
      up.app p (unitD0 u p) :=
  congrArg (fun x : p.Oˣ => up.app p (.ofMul x))
    (_root_.Units.ext (t.germ_appTop u.val))

abbrev constUp : (Const n X).Hom (C X (ZMod n)) :=
  AbSh.Hom.const _ AddEquiv.ulift.symm.toAddMonoidHom

abbrev constDown : (C X (ZMod n)).Hom (Const n X) :=
  AbSh.Hom.const _ AddEquiv.ulift.toAddMonoidHom

variable (z : On n X)

abbrev i : (C X (ZMod n)).Hom (Units X) :=
  up.comp (z.expSh.comp constDown)

abbrev power (X : Scheme.{0}) (n : ℕ) : (Units X).Hom (Units X) :=
  up.comp ((powSh X n).comp down)

lemma ses : AbSh.ShortExact (i z) (power X n) where
  inj p a b h := congrArg ULift.up (z.expSh_injective p (congrArg ULift.down h))
  exact p := Function.Exact.of_ladder_addEquiv_of_exact
    AddEquiv.ulift.symm AddEquiv.ulift.symm AddEquiv.ulift.symm rfl rfl (z.expSh_exact p)
  surj p x := by
    obtain ⟨y,hy⟩ := z.powSh_surjective p x.down
    exact ⟨ULift.up y, congrArg ULift.up hy⟩

lemma exp_sec (U : X.Etale) (b : ZMod n) :
    ((iso X (small (ZMod n))).hom ≫ (E X).map (i z)).hom.app (op U)
        (generator X (small (ZMod n)) (op U) ⟨b⟩) =
      sec U (.ofMul (U.hom.unitMap (z.exp b))) := by
  change ((E X).map (i z)).hom.app (op U)
    (value X (small (ZMod n)) (op U) ⟨b⟩) = _
  refine germ_ext (Units X) (op U) _ _ fun p t => ?_
  rw [germ_map, germ_value, sec_unit]
  rfl

lemma pow_sec (U : X.Etale) (r : Γ(U.left, ⊤)ˣ) :
    ((E X).map (power X n)).hom.app (op U) (sec U (.ofMul r)) = sec U (.ofMul (r ^ n)) :=
  germ_ext (Units X) (op U) _ _ fun p t =>
    congrArg (fun x : p.Oˣ => up.app p (.ofMul x))
      (_root_.Units.ext (map_pow t.germ r.val n).symm)

variable (u : Γ(X, ⊤)ˣ)

def gsec : (Units X).Sections :=
  up.onSection (Sh.const (EtSite X) Unit) (Sheets.mkGlobal _ _ (unitD0_global u))

def gen : AbSh.intSh (EtSite X) ⟶ Units X :=
  (Units X).intSection.symm (gsec u)

def unit : (const X).obj (small ℤ) ⟶ sheaf X :=
  (iso X (small ℤ)).hom ≫ (E X).map (gen u)

lemma one (U : X.Etale) :
    (unit u).hom.app (op U) (generator X (small ℤ) (op U) ⟨1⟩) =
      sec U (.ofMul (U.hom.unitMap u)) := by
  change ((E X).map (gen u)).hom.app (op U) (value X (small ℤ) (op U) ⟨1⟩) = _
  refine germ_ext (Units X) (op U) _ _ fun p t => ?_
  rw [germ_map,germ_value (small ℤ),sec_unit]
  exact congrArg (fun s => s.app p ()) ((Units X).intSection.apply_symm_apply (gsec u))

lemma class_unit :
    toH (Units X) 0 ((Units X).hZero (gsec u)) = Ext.mk₀ (unit u) := by
  rw [← (Units X).intSection.apply_symm_apply (gsec u)]
  exact toH_intClass (gen u)

attribute [local irreducible] CxSh.god CxSh.Hom.rg

lemma conn_neg :
    (ses z).conn (j := 1) rfl ((Units X).hZero (gsec u)) =
      - (model X (ZMod n)).isoH 1 (z.kummer u) := by
  obtain ⟨v,hv,e⟩ := Cx.cl_surj (z.kummer u)
  let k := AbSh.constantE1 _ _ v
  have h : z.expSh.Connecting (powSh X n) (unitD0 u) (-k) :=
    (hasKummer_iff_kummer ..).mpr ⟨hv,e⟩
  have hh : (i z).Connecting (power X n) (fun p => gsec u p ()) (constUp.d1 (-k)) := by
    rw [← AbSh.Hom.arrow_d1]
    exact h.map constUp.arrow up.arrow up.arrow rfl rfl
  rw [(ses z).conn_connecting (gsec u) _ hh, ← e, ← map_neg _ v,
    ← map_neg _ ((Et.cochain _ X).cl v), ← Cx.cl_neg hv]
  let f := (model X (ZMod n)).toSingle
  change _ = f.rg.H 1 _
  rw [Cx.Hom.H_cl _ hv.neg,AbSh.clLow]
  refine congrArg _ (((C X (ZMod n)).asSingle 0).low1 (i := 1) rfl |>.injective ?_)
  rw [(AbSh.constantAsSingle (EtSite X) (ZMod n) 0).low1_hom _ f constUp,
    AddEquiv.apply_symm_apply]
  · rfl
  · rfl

lemma neg :
    absolute.iso X (ZMod n) 1 (z.kummer u) =
      - ((Ext.mk₀ (unit u)).comp (exact (ses z)).extClass rfl) := by
  change toH (C X (ZMod n)) 1 ((model X (ZMod n)).isoH 1 _) = _
  refine neg_eq_iff_eq_neg.mp ?_
  rw [← map_neg, ← conn_neg, ← class_unit]
  exact toH_conn (ses z) 0 _

end KProof

open KProof ToposInterop in
attribute [local instance] sheafify in
public theorem kummer_comparison (z : KummerRoot.On n X) :
    Nonempty (KummerComparison reps absolute z) :=
  ⟨{
    G := sheaf X
    sec := sec
    res := sec_res
    i := (E X).map (i z)
    pow := (E X).map (power X n)
    exp_sec := exp_sec z
    pow_sec := pow_sec
    zero := ((ses z).diagram.map (E X)).zero
    ses := exact (ses z)
    unit := unit
    one := one
    neg := neg z
  }⟩

end OAI.NumberTheory.Transcendence.EtID
