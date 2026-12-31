module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canonical
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Inflate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau

/-!
# A deck over the peak: realization criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open _root_.CategoryTheory AG Deck Ordnance
open scoped OnPeak

variable {A : Ordnance S} {f : Fan S} {X : A.PeakBody f} {e : Season f F}


structure Perch (X : A.PeakBody f) where
  Y : Deck X.O S.Rung
  valid : Y.Valid
  spar : Y.Spar
  π : Y.space ⟶ X.P.space
  over : π ≫ X.port = Y.map
  lifts : Inflates spar X.pos f A.T A.N
  same (L : ValEnv R.k) (z : spar.space L.R) :
    X.P.Same L (π.app (spar.src.app z)) (π.app (spar.tgt.app z))
  graph {F : _} {e : Season f F} : e.Active A.T A.N →
    ∀ (d p v x), Flew X e d p v x ↔
      ∃ y, Y.Arrived X.r e.t d p v y ∧ π.app y = x

section

variable (h : e.Active A.T A.N)

def order (h : e.Active A.T A.N) : Ordnance S :=
  { A with depth := e.L, positive := h.L_pos }

lemma order_active : (order (A := A) h).Active e.C e.t :=
  ⟨h.nonzero,h.small,rfl,h.tag⟩

include h
lemma calibration [PlateauAPI R] (Y : A.Rig) :
    Y.M.Calibrated Y.r e.t e.C :=
  (order_active h).calibrated ⟨_,Y.r,_,Y.nice,Y.loose,Y.high⟩

lemma Flew.param {d p v x} (hx : Flew X e d p v x) :
    X.farm.param.val x ≠ 0 :=
  (hx.layer.param.symm ▸ h.nonzero : (core.proj R.p F.ring (X.O.t.app (X.port.app x))) ≠ 0)

end

lemma eval_scaled {X : Space R.k} {g : GD X}
    {t : Parameter g} {x : X F.ring} (hx : t.val x ≠ 0) {s} (hs : 0 < s) :
    VDivR.eval (env F) x hx = s • VDivR.eval (F.valEnv hs) x hx := by
  apply RealCoeff.ext
  intro d
  erw [LinearMap.smul_apply,VDivR.eval_of,VDivR.eval_of]
  induction d with | div L =>
    obtain ⟨a⟩ := QC.Line.Frame.nonempty L.line.val x
    change VLine.height (env F) x hx L = s * VLine.height (F.valEnv hs) x hx L
    erw [VLine.height_eq _ _ L a rfl,VLine.height_eq _ _ L a rfl]
    exact (show ∀ y : F.K, (env F).val y = s * (F.valEnv hs).val y from fun y =>
      by change -Real.log ‖y‖ / 1 = s * (-Real.log ‖y‖ / s); field_simp) _

namespace Perch

variable [PlayAPI R] (P : Perch X) (h : e.Active A.T A.N)

def play : P.Y.Activation X.r e.C where
  t := e.t
  pos := h.L_pos
  q := (order_active h).q
  hq := (order_active h).red_q
  scene := (order_active h).at_q
  unique := PlayAPI.unique P.valid X.r h.L_pos
open Duo
include h P

lemma lit : Lit A.T A.N (P.play h) :=
  ⟨rfl,(order_active h).drift,rfl⟩

lemma compatible : (stage e).Compatible (P.play h) P.spar :=
  Inflates.compatible (hl:=X.pos) P.lifts h (P.lit h)

variable (d : A.D.Stone)

lemma flew (x : e.C.Framed) (v : F.Vec S.Rung) :
    Flew X e d x.pilot v (P.π.app ((P.play h).pt d x v)) :=
  (P.graph h ..).mpr ⟨_,(P.play h).arrived ..,rfl⟩

lemma fare (a : Cradle e) :
    Fare X d a.site (X.dome.survey e d a.site) := by
  have eq : Scene.twice (mate a.site false) (mate a.site true) = a.site := twice_mate _
  have ex : ∃ m, Fare X d a.site m := ⟨_,a,rfl,_,P.flew h d ..,Flew.param h (P.flew h d ..),rfl⟩
  have key := OnPeak.realizes (x:=mate a.site false) (y:=mate a.site true)
    (X:=X) (d:=d) (e:=e) (by rwa [eq])
  rwa [eq] at key

lemma survey (a : Cradle e) {x} (hx : Flew X e d a.x.pilot a.vec x) :
    X.dome.survey e d a.site = VDivR.eval (env F) x (hx.param h) := by
  obtain ⟨b,k,_,hb,_,eq⟩ := P.fare h d a
  obtain ⟨y,arr,rfl⟩ := (P.graph h ..).mp hx
  obtain ⟨z,arr',rfl⟩ := (P.graph h ..).mp hb
  obtain rfl := (P.play h).unique d _ _ |>.unique arr ((P.play h).arrived ..)
  obtain rfl := (P.play h).unique d _ _ |>.unique arr' ((P.play h).arrived ..)
  obtain ⟨_,p,s,t,-⟩ := connects_site (P.compatible h) k d
  have same := P.same (env F) p
  erw [s,t] at same
  exact eq.trans (same _ _)

lemma touch (a : Cradle e) :
    ∃ t : X.farm.param.Touch, X.dome.survey e d a.site = e.L • t.eval := by
  have hx := P.flew h d a.x a.vec
  refine ⟨⟨F.valEnv h.L_pos, _,hx.param h, ?_⟩,
    (P.survey h d a hx).trans (eval_scaled _ h.L_pos)⟩
  have eq : X.farm.param.val (P.π.app ((P.play h).pt d a.x a.vec)) = e.t := hx.layer.param
  erw [eq]
  exact div_self h.L_pos.ne'

set_option backward.isDefEq.respectTransparency.types false in
lemma read_arrow {Y : A.PeakBody f} (Q : Perch Y)
    (i : X.Arrow Y) (a : Cradle e) (α) :
    Y.dome.survey e d a.site (i.phi.transplant.fee α) =
      X.dome.survey e d a.site α := by
  let y := Q.π.app ((Q.play h).pt d a.x a.vec)
  have hy : Flew Y e d a.x.pilot a.vec y := Q.flew ..
  have hx : Flew X e d a.x.pilot a.vec (i.phi.map.app y) := by
    refine ⟨?_,?_⟩
    · have arr := hy.layer.mono i.phi.layer i.reads
      rw [i.unit] at arr
      erw [← Space.comp_app,i.over]
      simpa using! arr
    · erw [← Space.comp_app,i.dir]
      exact hy.dir
  rw [Q.survey h d a hy,P.survey h d a hx]
  exact VDivR.eval_pull _ _ _ i.phi.away _

end Perch

set_option backward.isDefEq.respectTransparency.types false in
lemma Perch.read_dock [PlateauAPI R] (P : Perch X) (h : e.Active A.T A.N)
    (d) {Y : A.Rig} (i : Y.Dock X) (a : Cradle e) (α) :
    X.dome.survey e d a.site (i.phi.transplant.fee α) =
      Y.M.read Y.r e.t a.x.strings d α := by
  let x := P.π.app ((P.play h).pt d a.x a.vec)
  have hx : Flew X e d a.x.pilot a.vec x := P.flew ..
  have arr : Y.M.Arrived Y.r e.t a.x.pilot d (i.phi.map.app x) := by
    have k := hx.layer.mono i.phi.layer i.reads
    rw [i.unit] at k
    erw [Model.Arrived, ← Space.comp_app,i.over]
    simpa using! k
  rw [P.survey h d a hx, (calibration h Y).read_spec a.x arr, eval_scaled _ h.L_pos]
  exact congrArg (e.L • ·) (VDivR.eval_pull (F.valEnv h.L_pos) (hx.param h) i.phi.gdMap i.phi.away α)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
