module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Theatre
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Zones
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsPinching
import OAI.NumberTheory.Langlands.FundamentalCurve.CrossMap

/-!
# The physical theatre
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory TimeGroup Shadow Via Forms Global _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape
open scoped InnerProductSpace

variable {k : Type} [Field k] {C : Canvas k}
variable {i j l : Shape}

abbrev high (C : Canvas k) := C.D.sc.meter k
abbrev lowMeter (C : Canvas k) := C.X.sc.meter k

/-- From low to high, heights on rational inputs are unchanged. -/
structure Amplifies (C : Canvas k) : Prop where
  rat {x} : C.lowMeter.rat x → C.high.rat x
  height {x} : C.lowMeter.rat x → C.high.height x = C.lowMeter.height x

def road (C : Canvas k) z u x :=
  C.d.move u (C.D.sc.tr z x)

private theorem path {W : Type} {P : Pool W} {d : Model k P} {G : Ground} {A : Arena G}
    (s : Scores A d.R) [s.Play d] (z u) :
    (s.meter k).Through (s.meter k) (scale z)
      (fun x => d.move u (s.tr z x)) where
  nonneg := (scale_pos z).le
  one := by rw [(s.through_tr z).one, map_one]
  mul x y := by rw [(s.through_tr z).mul x y, map_mul]
  rat h := (s.through_move u).rat ((s.through_tr z).rat h)
  bound := by
    refine ⟨0,fun x h => ?_⟩
    change |s.height _ - scale z * s.height x| ≤ 0
    rw [(s.pres_move _).height (s.rat_tr z h), s.height_tr z h]
    simp

theorem highRoad (C : Canvas k) (z u) :
    C.high.Through C.high (scale z) (C.road z u) :=
  path ..
theorem Amplifies.laneRoad (a : Amplifies C) (z u) :
    C.lowMeter.Through C.high (scale z) (C.road z u) where
  nonneg := (scale_pos z).le
  one := (C.highRoad ..).one
  mul x y := (C.highRoad ..).mul (a.rat x) (a.rat y)
  rat x := (C.highRoad ..).rat (a.rat x)
  bound :=
    let ⟨d,h⟩ := (C.highRoad z u).bound
    ⟨d,fun x hx => (a.height hx) ▸ h x (a.rat hx)⟩

variable (Z : C.Zones) (U : C.Scorebook)
theorem maps (a : C.Amplifies) (f : C.Arrow i j) (p : C.Plan f) :
    (Z.desk U j).Maps (Z.desk U i) (scale (C.label f)) (C.base f p) where
  ok := frontMap U f p
  word w := ⟨_, fun _ hx => (C.sub f).map_mem hx p⟩
  scale := by
    cases i <;> cases j
    all_goals
      try exact False.elim f.base.base.ok
      try exact ⟨_, C.highRoad .., C.read_map f p⟩
    · exact ⟨_, a.laneRoad .., C.read_map f p⟩
    · refine ⟨_,path C.X.sc (time _ (C.label f).1.toAdd) ((C.sub f).wireMove p), fun x => ?_⟩
      exact (C.read_map f p x).trans (congrArg (C.d.move _)
        (C.includes.tr (C.X.ok _ x).rat (C.label f)))
variable [Points k] [HaveOmega k] [RatPSD.StepAction] [Points.HeightAPI k]

omit [HaveOmega k] [RatPSD.StepAction] in
private theorem travel_comp {X Y Z : Desk k} [X.Valid] [Y.Valid] [Z.Valid]
    {f g h c d e} (u : X.Maps Y c f) (v : Y.Maps Z d g) (w : X.Maps Z e h)
    (t : h = f ≫ g) (x) :
    w.travel x = v.travel (u.travel x) := by
  have r : w.total = u.total ≫ v.total := by
    have : Epi X.probe.inc := Probe.instEpiCommAlgCatInc _
    rw [← cancel_epi X.probe.inc]
    simp [Desk.Maps.total, Probe.Extends.comm_assoc, Probe.Extends.comm, t]
  induction x using X.q.denseRange_of.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p => rw [w.travel_of,u.travel_of,v.travel_of,r,Phi.map_comp]

private theorem transfer_eq {X Y : Desk k} [X.Working] [Y.Working]
    {f g c d} (u : X.Maps Y c f) (v : X.Maps Y d g) (e : c = d) (t : f = g) :
    u.transfer = v.transfer := by subst d; subst g; rfl

theorem lights [Pinching k] (h : Z.Placed U) (i) : (Z.desk U i).Working :=
  have := h.valid i
  (h.equipped i).working

variable [∀ i, (Z.desk U i).Working] (a : C.Amplifies)

abbrev house (a : C.Amplifies) : Theatre U where
  X i := (Z.desk U i).room
  row {i} := (Z.desk U i).move
  jump f p := (maps Z U a f p).transfer
theorem active [Pinching k] (h : Z.Placed U) : (house Z U a).hall.Active where
  base _ _ := rfl
  now {i} s := transfer_eq (maps Z U a _ _) ((Z.desk U i).row_maps s)
    (by change Real.exp 0 = 1; exact Real.exp_zero) (C.now_base s)
  norm f p := (maps Z U a f p).norm_travel_sq
  comp e p q := travel_comp (maps Z U a _ q) (maps Z U a _ p)
    (maps Z U a _ _) (C.then_base e p q)
  regular {i} z hz := (h.equipped i).features.regular z
    (let ⟨w,g,k⟩ := hz.step
     ⟨w,g,Subtype.ext k⟩)

theorem supply [Pinching k] (h : Z.Placed U) : (house Z U a).hall.Supply where
  observer i :=
    let ⟨o,x,_,z⟩ := (h.equipped i).features.pinch
    ⟨o,x,z⟩
  merge i := (h.equipped i).features.merge

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
