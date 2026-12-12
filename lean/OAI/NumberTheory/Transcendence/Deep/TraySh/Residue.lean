module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.G
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLExtra
public import OAI.NumberTheory.Transcendence.Deep.Tray.Residue

/-!
# Residue

For a tray sheaf `A`, `A.red : A.src.Hom A.res` is the quotient map
to the residue log ring. `A.resLift` gives the universal property.
Also for diagrams. Also, the Godement comonad commutes with residue, via `G.trayResMap`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TraySh

open Site (G)

variable {S : Site} {T : Site} {U : Site}

section
variable (A : TraySh S)

abbrev resStalk (p : S.pt) := (A.stalk p).res
abbrev redStalk (p : S.pt) : (A.src.stalk p).Hom (A.resStalk p) := (A.stalk p).red

def resCoact (p : S.pt) : (A.resStalk p).Hom (G.pl A.resStalk p) :=
  (A.stalk p).resLift (G.pl_isLog A.resStalk (fun q => (A.stalk q).res_isLog) p)
    ((G.mapPL (P := A.src.stalk) A.redStalk p).comp (A.src.coact p)) (by
      intro x hx
      change G.map (fun q => (A.stalk q).red0) (A.src.A.sheets.coact p x) = 0
      have h := A.open_J.coact hx
      generalize A.src.A.sheets.coact p x = y at *
      induction y, h using G.Pred.inductionOn with | _ _ _ z hs =>
      rw [G.map_germ, ← G.germ_zero z]
      exact G.germ_congr (fun q w => (A.stalk q).red_zero.mpr (hs q w)))

lemma resCoact_red (p) :
    (A.resCoact p).comp (A.redStalk p) =
      (G.mapPL (P := A.src.stalk) A.redStalk p).comp (A.src.coact p) :=
  Tray.resLift_red ..

lemma isCoaction_resCoact : G.IsPLCoaction A.resCoact :=
  A.src.isCoaction.desc A.redStalk
    (fun q => (A.stalk q).red_ring_surjective)
    (fun q => (A.stalk q).red_map_surjective) A.resCoact_red

@[implicit_reducible]
def res : PLRingSh S :=
  .ofCoalgebra A.resCoact A.isCoaction_resCoact

lemma res_coact (p) : A.res.coact p = A.resCoact p :=
  PLRingSh.ofCoalgebra_coact ..

def red : A.src.Hom A.res :=
  .ofCoactVertical A.redStalk (fun p => by rw [A.res_coact, A.resCoact_red])

lemma res_stalk (p) : A.res.stalk p = (A.stalk p).res := rfl

lemma red_stalk (p) : A.red.stalk p = (A.stalk p).red := rfl

lemma res_isLog : A.res.log.IsLog := fun p => (A.stalk p).res_isLog

lemma red_onto : A.red.Onto :=
  ⟨fun p => (A.stalk p).red_ring_surjective, fun p => (A.stalk p).red_map_surjective⟩

lemma red_isIso (h : ∀ p, (A.stalk p).J = ⊥) : A.red.IsIso :=
  fun p => (A.stalk p).red_isIso (h p)

end

attribute [local implicit_reducible] Geom.id Geom.comp

variable {A : TraySh S} {A' : TraySh S} {B : TraySh T} {B' : TraySh T} {C : TraySh U}
variable {P : PLRingSh T} {f f' : Geom T S} {g : Geom U T}

lemma res_ext {u v : A.res.Map P f} (e : u.pre A.red = v.pre A.red) : u = v :=
  A.red_onto.cancel_pre.mp e

lemma res_arrow_ext {u v : A.res.Arrow P}
    (e : u.comp A.red.arrow = v.comp A.red.arrow) : u = v :=
  A.red_onto.cancel_right.mp e

section
variable (A) (hp : P.log.IsLog) (u : A.src.Map P f)
  (hu : ∀ p, ∀ x ∈ (A.stalk (f p)).J, (u.stalk p).ring x = 0)

def resLift : A.res.Map P f :=
  A.red_onto.desc u
    (fun p => (A.stalk (f p)).resLift (hp p) (u.stalk p) (hu p))
    (fun _ => Tray.resLift_red ..)

lemma resLift_stalk (p) : (A.resLift hp u hu).stalk p =
    (A.stalk (f p)).resLift (hp p) (u.stalk p) (hu p) := rfl

lemma resLift_red : (A.resLift hp u hu).pre A.red = u :=
  PLRingSh.Map.ext_stalk (fun p => (A.stalk (f p)).resLift_red (hp p) (u.stalk p) (hu p))

end

namespace Map

def res (u : Map f A B) : A.res.Map B.res f :=
  A.red_onto.desc (u.src.post B.red) (fun p => (u.app p).res) (fun p => (u.app p).res_red)

lemma res_stalk (u : Map f A B) (p) : u.res.stalk p = (u.app p).res := rfl

lemma res_stalk' (u : Map f A B) (p q) (e : f p = q) :
    u.res.stalk' p q e = (u.app' p q e).res := by subst q; rfl

lemma res_red (u : Map f A B) : u.res.pre A.red = u.src.post B.red :=
  PLRingSh.Map.ext_stalk (fun p => (u.app p).res_red)

lemma id_res : (id A).res = .id _ :=
  PLRingSh.Map.ext_stalk (fun _ => Tray.Hom.id_res)

lemma comp_res (v : Map g B C) (u : Map f A B) :
    (v.comp u).res = v.res.comp u.res :=
  PLRingSh.Map.ext_stalk (fun _ => Tray.Hom.comp_res ..)

lemma pre_res (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).res = u.res.pre v.res :=
  PLRingSh.Map.ext_stalk (fun _ => Tray.Hom.comp_res ..)

lemma post_res (u : Map f A B) (v : B.Hom B') :
    (u.post v).res = u.res.post v.res :=
  PLRingSh.Map.ext_stalk (fun _ => Tray.Hom.comp_res ..)

lemma IsIso.src {u : Map f A B} (h : u.IsIso) : u.src.IsIso := fun p => (h p).src

lemma IsIso.res {u : Map f A B} (h : u.IsIso) : u.res.IsIso := fun p => (h p).res

end Map

@[implicit_reducible]
def Arrow.res (u : A.Arrow B) : A.res.Arrow B.res :=
  u.toMap.res.arrow

lemma Arrow.res_base (u : A.Arrow B) : u.res.base = u.base := rfl

lemma Arrow.res_toMap (u : A.Arrow B) : u.res.toMap = u.toMap.res := rfl

lemma Arrow.id_res : (Arrow.id A).res = .id _ :=
  congrArg PLRingSh.Map.arrow Map.id_res

lemma Arrow.comp_res (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).res = v.res.comp u.res :=
  congrArg PLRingSh.Map.arrow (Map.comp_res v.toMap u.toMap)

lemma Arrow.res_red (u : A.Arrow B) :
    u.res.comp A.red.arrow = B.red.arrow.comp u.src := by
  have h := congrArg PLRingSh.Map.arrow u.toMap.res_red
  rw [PLRingSh.Map.pre_arrow, PLRingSh.Map.post_arrow] at h
  exact h

lemma Map.arrow_res (u : Map f A B) : u.arrow.res = u.res.arrow := rfl

lemma Map.congr_res {u : Map f A B} {v : Map f' A B} (h : u.arrow = v.arrow) :
    u.res.arrow = v.res.arrow :=
  by rw [← arrow_res, ← arrow_res, h]

/-! ## Constant objects -/

def constRes (S : Site) (X : Tray) : (const S X).res.Hom (.const S X.res) :=
  (const S X).red_onto.desc ((constSrc S X).post (.const _ X.red)) (fun _ => .id _) (fun _ => rfl)

variable {X : Tray} {Y : Tray}

lemma constRes_stalk (p) : (constRes S X).stalk p = .id _ := rfl

def constResInv (S : Site) (X : Tray) : (PLRingSh.const S X.res).Hom (const S X).res :=
  let u := PLRingSh.Map.const (.id S) X.red
  have hu : u.Onto := ⟨fun _ => X.red_ring_surjective, fun _ => X.red_map_surjective⟩
  hu.desc ((constSrcInv S X).post (const S X).red) (fun _ => .id _) (fun _ => rfl)

lemma constResInv_stalk (p) : (constResInv S X).stalk p = .id _ := rfl

lemma constRes_post : (constRes S X).post (constResInv S X) = .id _ := rfl

lemma constResInv_post : (constResInv S X).post (constRes S X) = .id _ := rfl

lemma constMap_res (f : Geom T S) (u : X.Hom Y) :
    (constMap f u).res.post (constRes T Y) =
      (PLRingSh.Map.const f u.res).pre (constRes S X) := rfl

lemma constMap_res' (f : Geom T S) (u : X.Hom Y) :
    (constMap f u).res.pre (constResInv S X) =
      (PLRingSh.Map.const f u.res).post (constResInv T Y) := rfl

end OAI.NumberTheory.Transcendence.TraySh

namespace OAI.NumberTheory.Transcendence.TrayCoeffs
open CategoryTheory

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp

variable {J : Type*} [Category* J] {I : Type*} [Category* I]
variable {S : Sites J} {T : Sites J} {U : Sites J}

section
variable (A : TrayCoeffs S)

@[implicit_reducible]
def res : PLRingCoeffs S where
  obj i := (A.obj i).res
  move g := (A.move g).res
  move_id i := (congrArg TraySh.Arrow.res (A.move_id i)).trans TraySh.Arrow.id_res
  move_comp g h := (congrArg TraySh.Arrow.res (A.move_comp g h)).trans (TraySh.Arrow.comp_res ..)

lemma res_obj (i) : A.res.obj i = (A.obj i).res := rfl

lemma res_move {i j} (g : i ⟶ j) : A.res.move g = (A.move g).res := rfl

def red : A.src.Hom A.res where
  app i := (A.obj i).red
  naturality g := (A.move g).arrow.res_red

lemma red_app (i) : A.red.app i = (A.obj i).red := rfl

lemma red_onto : A.red.Onto := fun i => (A.obj i).red_onto

lemma red_isIso (h : ∀ i p, ((A.obj i).stalk p).J = ⊥) : A.red.IsIso :=
  fun i => (A.obj i).red_isIso (h i)

end

variable {A : TrayCoeffs S} {A' : TrayCoeffs S}
variable {B : TrayCoeffs T} {B' : TrayCoeffs T} {C : TrayCoeffs U}
variable {P : PLRingCoeffs T} {f f' : T.Map S} {g : U.Map T}

lemma res_ext {u v : PLRingCoeffs.Map f A.res P} (e : u.pre A.red = v.pre A.red) : u = v :=
  A.red_onto.cancel_pre.mp e

lemma res_arrow_ext {u v : A.res.Arrow P}
    (e : u.comp A.red.arrow = v.comp A.red.arrow) : u = v :=
  A.red_onto.cancel_right.mp e

section
variable (A) (hp : ∀ i, (P.obj i).log.IsLog) (u : PLRingCoeffs.Map f A.src P)
  (hu : ∀ i p, ∀ x ∈ ((A.obj i).stalk (f.app i p)).J, ((u.app i).stalk p).ring x = 0)

def resLift : PLRingCoeffs.Map f A.res P :=
  A.red_onto.desc u
    (fun i => (A.obj i).resLift (hp i) (u.app i) (hu i))
    (fun _ => TraySh.resLift_red ..)

lemma resLift_app (i) :
    (A.resLift hp u hu).app i = (A.obj i).resLift (hp i) (u.app i) (hu i) := rfl

lemma resLift_red : (A.resLift hp u hu).pre A.red = u :=
  PLRingCoeffs.Map.ext (funext fun _ => TraySh.resLift_red ..)

end

namespace Map

def res (u : Map f A B) : PLRingCoeffs.Map f A.res B.res :=
  A.red_onto.desc (u.src.post B.red) (fun i => (u.app i).res) (fun i => (u.app i).res_red)

lemma res_app (u : Map f A B) (i) : u.res.app i = (u.app i).res := rfl

lemma res_red (u : Map f A B) : u.res.pre A.red = u.src.post B.red :=
  PLRingCoeffs.Map.ext (funext fun i => (u.app i).res_red)

lemma id_res : (id A).res = .id _ :=
  PLRingCoeffs.Map.ext (funext fun _ => TraySh.Map.id_res)

lemma comp_res (v : Map g B C) (u : Map f A B) :
    (v.comp u).res = v.res.comp u.res :=
  PLRingCoeffs.Map.ext (funext fun _ => TraySh.Map.comp_res ..)

lemma pre_res (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).res = u.res.pre v.res :=
  PLRingCoeffs.Map.ext (funext fun _ => TraySh.Map.pre_res ..)

lemma post_res (u : Map f A B) (v : B.Hom B') :
    (u.post v).res = u.res.post v.res :=
  PLRingCoeffs.Map.ext (funext fun _ => TraySh.Map.post_res ..)

lemma IsIso.src {u : Map f A B} (h : u.IsIso) : u.src.IsIso := fun i => (h i).src

lemma IsIso.res {u : Map f A B} (h : u.IsIso) : u.res.IsIso := fun i => (h i).res

end Map

@[implicit_reducible]
def Arrow.res (u : A.Arrow B) : A.res.Arrow B.res :=
  u.toMap.res.arrow

lemma Arrow.res_base (u : A.Arrow B) : u.res.base = u.base := rfl

lemma Arrow.res_toMap (u : A.Arrow B) : u.res.toMap = u.toMap.res := rfl

lemma Arrow.id_res : (Arrow.id A).res = .id _ :=
  congrArg PLRingCoeffs.Map.arrow Map.id_res

lemma Arrow.comp_res (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).res = v.res.comp u.res :=
  congrArg PLRingCoeffs.Map.arrow (Map.comp_res v.toMap u.toMap)

lemma Arrow.res_red (u : A.Arrow B) :
    u.res.comp A.red.arrow = B.red.arrow.comp u.src := by
  have h := congrArg PLRingCoeffs.Map.arrow u.toMap.res_red
  rw [PLRingCoeffs.Map.pre_arrow, PLRingCoeffs.Map.post_arrow] at h
  exact h

lemma Map.arrow_res (u : Map f A B) : u.arrow.res = u.res.arrow := rfl

lemma Map.congr_res {u : Map f A B} {v : Map f' A B} (h : u.arrow = v.arrow) :
    u.res.arrow = v.res.arrow :=
  by rw [← arrow_res, ← arrow_res, h]

lemma reindex_res (A : TrayCoeffs S) (F : I ⥤ J) :
    (A.reindex F).res = A.res.reindex F := rfl

lemma Map.reindex_res (u : Map f A B) (F : I ⥤ J) :
    (u.reindex F).res = u.res.reindex F := rfl

lemma preMap_res (A : TrayCoeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.preMap η).res = A.res.preMap η := rfl

variable {X : Tray} {Y : Tray}

def constRes (S : Sites J) (X : Tray) : (const S X).res.Hom (.const S X.res) :=
  PLRingCoeffs.vertical (fun _ => TraySh.constRes _ X) (fun _ _ => (Tray.Hom.id_res (T := X)).symm)

def constResInv (S : Sites J) (X : Tray) :
    (PLRingCoeffs.const S X.res).Hom (const S X).res :=
  PLRingCoeffs.vertical (fun _ => TraySh.constResInv _ X) (fun _ _ => Tray.Hom.id_res (T := X))

lemma constRes_app (i) : (constRes S X).app i = TraySh.constRes _ X := rfl

lemma constResInv_app (i) : (constResInv S X).app i = TraySh.constResInv _ X := rfl

lemma constRes_post : (constRes S X).post (constResInv S X) = .id _ := rfl

lemma constResInv_post : (constResInv S X).post (constRes S X) = .id _ := rfl

lemma constMap_res (f : T.Map S) (u : X.Hom Y) :
    (constMap f u).res.post (constRes T Y) =
      (PLRingCoeffs.constMap f u.res).pre (constRes S X) := rfl

lemma constMap_res' (f : T.Map S) (u : X.Hom Y) :
    (constMap f u).res.pre (constResInv S X) =
      (PLRingCoeffs.constMap f u.res).post (constResInv T Y) := rfl

end OAI.NumberTheory.Transcendence.TrayCoeffs

/-! ## Godement comonad and residue -/

namespace OAI.NumberTheory.Transcendence
namespace Site.G

variable {S : Site} (A : S.pt → Tray) {p : S.pt}

def traySrcMap (p : S.pt) : (pl (fun q => (A q).src) p).Hom (tray A p).src where
  ring := (trayD0 A p).toRingHom
  log := ⟨MonoidHom.id _, fun _ => rfl⟩

lemma traySrcMap_ring (x : GR A p) : (traySrcMap A p).ring x = trayD0 A p x := rfl

lemma traySrcMap_map (m : GM A p) : (traySrcMap A p).map m = m := rfl

lemma traySrcMap_isIso (p : S.pt) : (traySrcMap A p).IsIso :=
  ⟨(trayD0 A p).bijective, Function.bijective_id⟩

lemma map_red_zero (x : GR A p) :
    map (fun q => (A q).red0) x = 0 ↔ trayD0 A p x ∈ (tray A p).J := by
  rw [trayD0_mem]
  induction x using inductionOn with | _ _ _ y =>
  rw [map_germ, ← germ_zero y, germ_eq, pred_germ_iff]
  simp only [Tray.red_zero]

abbrev trayPLRes := pl (fun q => (A q).res)

def trayRedMap (p : S.pt) : (tray A p).src.Hom (trayPLRes A p) :=
  (mapPL (fun q => (A q).red) p).comp ((traySrcMap A p).symm (traySrcMap_isIso A p))

lemma trayRedMap_comp (p : S.pt) :
    (trayRedMap A p).comp (traySrcMap A p) = mapPL (fun q => (A q).red) p := by
  rw [trayRedMap, PLRing.Hom.comp_assoc, PLRing.Hom.symm_comp, PLRing.Hom.comp_id]

lemma trayRedMap_ring (x : GR A p) :
    (trayRedMap A p).ring (trayD0 A p x) = map (fun q => (A q).red0) x :=
  PLRing.Hom.congr_ring (trayRedMap_comp A p) x

def trayResMap (p : S.pt) : (tray A p).res.Hom (trayPLRes A p) :=
  (tray A p).resLift (pl_isLog _ (fun q => (A q).res_isLog) p) (trayRedMap A p)
    (fun x hx => by
      obtain ⟨x, rfl⟩ := (trayD0 A p).surjective x
      rw [trayRedMap_ring, map_red_zero]
      exact hx)

lemma trayResMap_red (p : S.pt) :
    (trayResMap A p).comp (tray A p).red = trayRedMap A p :=
  Tray.resLift_red ..

lemma trayResMap_square (p : S.pt) :
    (trayResMap A p).comp ((tray A p).red.comp (traySrcMap A p)) =
      mapPL (fun q => (A q).red) p := by
  rw [← PLRing.Hom.comp_assoc, trayResMap_red, trayRedMap_comp]

lemma trayResMap_ring (x : GR A p) :
    (trayResMap A p).ring ((tray A p).red0 (trayD0 A p x)) =
      map (fun q => (A q).red0) x :=
  PLRing.Hom.congr_ring (trayResMap_square A p) x

lemma trayResMap_map (m : GM A p) :
    (trayResMap A p).map ((tray A p).redM m) =
      map (fun q => (A q).redM) m :=
  PLRing.Hom.congr_map (trayResMap_square A p) m

lemma trayResMap_redTotal (x : GT A p) :
    (trayResMap A p).ring ((tray A p).redTotal x) =
      map (fun q => (A q).redTotal) x := by
  induction x using inductionOn with | _ _ s y =>
  obtain ⟨a, ha⟩ := Classical.axiom_of_choice (fun q =>
    Classical.axiom_of_choice (fun z => (A q).shadow (s q z)))
  have e := trayD0_val A (germ a y)
  rw [map_germ] at e
  have h : (show (tray A p).carrier from germ s y) -
      (trayD0 A p (germ a y)).val ∈ (tray A p).F 1 := by
    rw [e, ← germ_sub, tray_F]
    exact pred_germ y ha
  rw [(tray A p).redTotal_eq.mpr h, Tray.redTotal_deg0, trayResMap_ring, map_germ, map_germ]
  exact germ_congr (fun q z => ((Tray.redTotal_deg0 ..).symm.trans
    ((A q).redTotal_eq.mpr (ha q z)).symm))

lemma tray_redM_germ_eq {U : S.Obj} {s t : S.Fam (fun q => (A q).log.M) U}
    (h : ∀ q z, (A q).redM (s q z) = (A q).redM (t q z)) (y : S.ptOver U p) :
    (tray A p).redM (germ s y) = (tray A p).redM (germ t y) := by
  let δ : S.Fam (fun q => (A q).J) U := fun q z => (A q).ratio (h q z)
  let a : GR A p := germ (fun q z => (δ q z).val) y
  let d : (tray A p).J := ⟨trayD0 A p a, (trayD0_mem ..).mpr
    (pred_germ y (fun q z => (δ q z).property))⟩
  refine (tray A p).red_eq_iff_twist.mpr ⟨d, ?_⟩
  have e : germ (fun q z => (A q).twist (δ q z)) y = (tray A p).twist d := by
    apply (tray A p).eq_twist
    change _ = 1 + trayD0 A p a
    rw [tray_α, map_germ, ← map_one (trayD0 A p), ← map_add]
    congr 1
    unfold a
    rw [← germ_one y, ← germ_add]
    exact germ_congr (fun q _ => (A q).α_twist _)
  rw [← e, ← germ_mul]
  exact germ_congr (fun q z => (A q).ratio_spec (h q z))

lemma trayResMap_isIso (p : S.pt) : (trayResMap A p).IsIso where
  ring_bijective := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x, rfl⟩ := (tray A p).red_ring_surjective x
      obtain ⟨x, rfl⟩ := (trayD0 A p).surjective x
      rw [trayResMap_ring, map_red_zero] at hx
      exact (tray A p).red_zero.mpr hx
    · intro x
      obtain ⟨x, rfl⟩ := map_surjective (fun q => (A q).red_ring_surjective) x
      exact ⟨_, trayResMap_ring A x⟩
  map_bijective := by
    constructor
    · intro x y h
      obtain ⟨x, rfl⟩ := (tray A p).red_map_surjective x
      obtain ⟨y, rfl⟩ := (tray A p).red_map_surjective y
      rw [trayResMap_map, trayResMap_map] at h
      induction x, y using inductionOn₂
      rw [map_germ, map_germ, germ_eq] at h
      obtain ⟨_, _, _, rfl, h⟩ := h
      rw [← germ_res, ← germ_res]
      exact tray_redM_germ_eq A h _
    · intro x
      obtain ⟨x, rfl⟩ := map_surjective (fun q => (A q).red_map_surjective) x
      exact ⟨_, trayResMap_map A x⟩

lemma trayResMap_natural {B : S.pt → Tray} (u : ∀ q, (A q).Hom (B q)) (p : S.pt) :
    (trayResMap B p).comp (mapTray u p).res =
      (mapPL (fun q => (u q).res) p).comp (trayResMap A p) := by
  apply PLRing.Hom.ext
  · refine RingHom.ext (fun x => ?_)
    obtain ⟨x, rfl⟩ := (tray A p).red_ring_surjective x
    obtain ⟨x, rfl⟩ := (trayD0 A p).surjective x
    change (trayResMap B p).ring ((mapTray u p).res.ring _) =
      map (fun q => (u q).res.ring) ((trayResMap A p).ring _)
    rw [Tray.Hom.res_red_ring, mapTray_d0, trayResMap_ring, trayResMap_ring, map_map, map_map]
    simp only [Tray.Hom.res_red_ring]
  · refine MonoidHom.ext (fun x => ?_)
    obtain ⟨x, rfl⟩ := (tray A p).red_map_surjective x
    change (trayResMap B p).map ((mapTray u p).res.map _) =
      map (fun q => (u q).res.map) ((trayResMap A p).map _)
    rw [Tray.Hom.res_red_map, mapTray_map, trayResMap_map, trayResMap_map, map_map, map_map]
    simp only [Tray.Hom.res_red_map]

end Site.G

namespace TraySh

open Site (G)
variable {S : Site} (A : TraySh S)

lemma coact_src (p : S.pt) :
    (A.coact p).src = (G.traySrcMap A.stalk p).comp (A.src.coact p) :=
  PLRing.Hom.ext (RingHom.ext (A.coact_f0 p)) rfl

lemma coact_res (p : S.pt) :
    (G.trayResMap A.stalk p).comp (A.coact p).res = A.res.coact p := by
  apply (A.stalk p).res_ext
  rw [PLRing.Hom.comp_assoc, Tray.Hom.res_red, A.coact_src,
    ← PLRing.Hom.comp_assoc _ _ (A.src.coact p),
    ← PLRing.Hom.comp_assoc _ _ (A.src.coact p), G.trayResMap_square]
  exact (A.red.coact_vertical p).symm

lemma map_redTotal : A.sheets.Map A.res.A.sheets (fun p => (A.stalk p).redTotal) := by
  rw [Sheets.map_iff_coact]
  intro p x
  change (A.res.coact p).ring _ = G.map _ ((A.coact p).f x)
  rw [← A.coact_res]
  change (G.trayResMap A.stalk p).ring ((A.coact p).res.ring _) = _
  rw [Tray.Hom.res_redTotal, G.trayResMap_redTotal]

end TraySh
end OAI.NumberTheory.Transcendence
