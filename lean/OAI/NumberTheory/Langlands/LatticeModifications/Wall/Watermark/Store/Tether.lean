module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Brim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Still

/-!
# Returning to the reservoir model

To distribute the model's pricing to other floors and traits, retain
a map to the model together with evaluation compatibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


open _root_.CategoryTheory

namespace Watermark

structure Store (S : Shape R) where
  l : ℕ
  M : Model (Layer.plain S l) 0
  e : VDivR M.farm.param

namespace Store

variable (s : Store S) (X : A.Rig)

structure Tether (d : VDivR X.farm.param) where
  le : s.l ≤ X.O.level
  map : X.M.space ⟶ s.M.space
  over : map ≫ s.M.map = X.M.map ≫ (X.O.forgetPlain le).map
  eval (V : ValEnv R.k) (x : X.M.space V.R) (hx hx') :
    VDivR.eval V x hx d = VDivR.eval V (map.app x) hx' s.e

variable {s X} {d : VDivR X.farm.param}

lemma Tether.time (t : s.Tether X d) {E} (x : X.M.space E) :
    s.M.farm.param.val (t.map.app x) = X.farm.param.val x := by
  change (Layer.plain S s.l |>.param 0).val (s.M.map.app _) = _
  rw [← comp_app,t.over]
  rfl

def Tether.pull (t : s.Tether X d) {Y : A.Rig} (f : X.Arrow Y) :
    s.Tether Y (f.transplant.fee d) where
  le := t.le.trans (ENat.natCast_le_natCast.mp f.map.layer.le)
  map := f.map.map ≫ t.map
  over := by
    rw [Category.assoc,t.over,← Category.assoc,f.map.over,Category.assoc,
      ← f.map.layer.trans_forgetPlain f.unit t.le]
    rfl
  eval _ _ hx _ := (f.spill_eval hx).trans (t.eval _ _ _ _)

def Open (s : Store S) (b : Badge S R.home) : Prop :=
  b.Settled s.l ∧ ∃ h : Gauge S s.l, Brim b h ∧ s.M.Captures h s.e

variable {b : Badge S R.home}

lemma Tether.measure (t : s.Tether X d) {h : Gauge S s.l} (hc : s.M.Captures h s.e)
    (V : ValEnv R.k) (x : X.M.space V.R) (hx) :
    VDivR.eval V x hx d =
      h V ⟨(X.O.forgetPlain t.le).map.app (X.M.map.app x),hx⟩ := by
  have hx' : s.M.farm.param.val (t.map.app x) ≠ 0 := by rwa [t.time]
  refine (t.eval V x hx hx').trans ((congrFun (congrFun hc V) ⟨_,hx'⟩).trans ?_)
  exact congrArg (h V) (Subtype.ext (congrArg (fun g => g.app x) t.over))

lemma Tether.vanish_of (t : s.Tether X d) (set : b.Settled s.l)
    {h : Gauge S s.l} (hc : s.M.Captures h s.e)
    (support : ∀ (V : ValEnv R.k) (x) (hx), h V ⟨x,hx⟩ ≠ 0 →
      ptMap (Layer.plain S s.l).base (V.center x) ∈ b.shade s.l)
    (v : X.farm.param.Touch) (hv : v.center ∉ X.arbor b) : v.eval d = 0 := by
  refine (t.measure hc _ _ v.hx).trans (by_contra fun n => hv ?_)
  have e := support _ _ _ n
  have le := ENat.natCast_le_natCast.mpr t.le
  let Y := Layer.plain S s.l
  have eq : (X.O.forgetPlain t.le).map ≫ Y.base = X.O.base ≫ S.forget le := rfl
  erw [ValEnv.center, ← ptMap_point, ← ptMap_comp, eq, ptMap_comp,
      ← Set.mem_preimage,set, ← ptMap_point] at e
  exact e

lemma Tether.used [PlateauAPI R] (t : s.Tether X d) (sp : Springboard S)
    {h : Gauge S s.l} (hc : s.M.Captures h s.e)
    {F} {C : Scene S F} {z} (act : A.Active C z) (x : C.Strings) (i) :
    ∃ (r : Reading A.D (Layer.plain S s.l)) (y : C.Framed), ∃ p hp,
      x = y.strings ∧ X.M.read X.r z x i d = h F.naturalEnv ⟨p,hp⟩ ∧
      r.Arrived z y.pilot i p := by
  obtain ⟨_,⟨r⟩⟩ := sp A.D s.l
  obtain ⟨y,rfl⟩ := Scene.strings_surjective x
  obtain ⟨p,hp⟩ := ((act.calibrated X).unique y.pilot i).exists
  erw [act.read_unscaled y hp (hp.param.symm ▸ act.nonzero),t.measure hc]
  refine ⟨r,y,_,_,rfl,rfl,?_⟩
  have g := Reading.Arrived.mono hp _ ((X.O.forgetPlain t.le).reads_plain X.r r)
  rwa [show (X.O.forgetPlain t.le).e = 1 from rfl,PNat.one_coe,pow_one] at g

lemma Tether.vanish (t : s.Tether X d) (hs : s.Open b)
    (v : X.farm.param.Touch) (hv : v.center ∉ X.arbor b) : v.eval d = 0 := by
  obtain ⟨set,_,br,hc⟩ := hs
  exact t.vanish_of set hc br.support v hv

lemma Tether.read [PlateauAPI R] (t : s.Tether X d) (sp : Springboard S) (hs : s.Open b)
    {F} {C : Scene S F} {z} (act : A.Active C z) (x : C.Strings) (i) :
    X.M.read X.r z x i d = (A.reservoirBasin b.coast).stoneHeight x i := by
  obtain ⟨_,_,br,hc⟩ := hs
  obtain ⟨r,y,p,hp,rfl,e,a⟩ := t.used sp hc act x i
  exact e.trans (br.pays act r y _ p hp a)

def Serves (s : Store S) (X : A.Rig) (r : ℝ) : Prop :=
  ∃ d, X.Apertured d r ∧ Nonempty (s.Tether X d)

lemma Serves.pull {r} (h : s.Serves X r) (ha : A.Armed) {Y : A.Rig} (f : X.Arrow Y) :
    s.Serves Y r := by
  obtain ⟨_,ap,⟨t⟩⟩ := h
  exact ⟨_,ap.pull ha f,⟨t.pull f⟩⟩

lemma climbs [ScreenAPI R] {l} (ha : A.Armed) (hb : (A.withFloor l).Armed)
    {r} {Y : (A.withFloor l).Rig} (hs : s.Serves Y r) :
    ∀ᶠ X : A.Rig in atTop, s.Serves X r := by
  obtain ⟨U,-,hu⟩ := hb.above_screen (U := Y.screen) Y.nice.layer A.floor
  obtain ⟨Z,⟨yz⟩,uz⟩ := hb.upper Y U
  obtain ⟨d,ap,⟨t⟩⟩ := hs.pull hb yz
  let V : A.Rig := ⟨Z.O,Z.r,Z.M,Z.nice,Z.loose,
    hu.trans (Screen.level_le (Ordnance.Rig.screen_le uz))⟩
  have sv : s.Serves V r := ⟨d,ap,⟨⟨t.le,t.map,t.over,t.eval⟩⟩⟩
  filter_upwards [eventually_ge_atTop V]
  rintro _ ⟨g⟩
  exact sv.pull ha g

end Store
end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
