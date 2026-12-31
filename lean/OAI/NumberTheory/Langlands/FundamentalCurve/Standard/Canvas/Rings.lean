module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.House
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.StableDesk
public import OAI.NumberTheory.Langlands.FundamentalCurve.StablePull

/-!
# The bare desks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory TimeGroup Shadow Via Forms Global _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape
open scoped InnerProductSpace

variable {k : Type} [Field k] {C : Canvas k}
variable {i j l : Shape}

variable [Points k]

abbrev Height (C : Canvas k) := C.high.St C.d
variable (Z : C.Zones) (U : C.Scorebook) 
  [HaveOmega k] [RatPSD.StepAction] [Points.HeightAPI k]
  [∀ i, (Z.desk U i).Working] (a : C.Amplifies)
  [C.high.HasSt C.d] [C.D.sc.HasStPull]

abbrev faceRead : (i : Shape) → (Z.desk U i).total →ₐ[k] C.d.R
  | left => (Z.desk U left).eval
  | mid S => (Z.desk U (mid S)).eval
  | right S => (Z.desk U (right S)).eval

def hum : (i : Shape) → Bare i → (Z.desk U i).P →L[ℂ] C.Height
  | left, _ =>
    have : (Z.desk U left).meter.HasSt (Z.desk U left).D :=
      inferInstanceAs (C.high.HasSt C.d)
    (Z.desk U left).proj
  | mid S, _ =>
    have : (Z.desk U (mid S)).meter.HasSt (Z.desk U (mid S)).D :=
      inferInstanceAs (C.high.HasSt C.d)
    (Z.desk U (mid S)).proj
  | right _, hi => hi.elim

abbrev tune : (house Z U a).hall.Music C.Height where
  pull := C.D.sc.stPull
  v := hum Z U _
section
omit [HaveOmega k] [RatPSD.StepAction]

omit [Points.HeightAPI k] [C.D.sc.HasStPull] [∀ i, (Z.desk U i).Working] in
private theorem stableDesk (hi : Bare i) : (Z.desk U i).meter.HasSt (Z.desk U i).D := by
  cases i <;> first | exact False.elim hi | exact inferInstanceAs (C.high.HasSt C.d)

omit [Points.HeightAPI k] [C.high.HasSt C.d] [C.D.sc.HasStPull] in
include a in
theorem faceRead_rat : C.high.Rational (faceRead Z U i) := by
  cases i
  · exact (Z.desk U left).evalRat
  · exact (Z.desk U (mid _)).evalRat
  · exact fun x => a.rat ((Z.desk U (right _)).evalRat x)

omit [Points.HeightAPI k] [C.D.sc.HasStPull] in
theorem hum_of (hi : Bare i) (p) :
    hum Z U i hi ((Z.desk U i).q.of p) =
      C.high.v C.d (faceRead Z U i) p := by
  have := stableDesk Z U hi
  cases i
  · exact (Z.desk U left).proj_of p
  · exact (Z.desk U (mid _)).proj_of p
  · exact False.elim hi

omit [Points.HeightAPI k] [C.high.HasSt C.d] [C.D.sc.HasStPull] in
theorem faceRead_road (hi : Bare i) (f : C.Arrow i j) p x :
    faceRead Z U i ((maps Z U a f p).total x) =
      C.road (C.label f) ((C.sub f).wireMove p) (faceRead Z U j x) := by
  cases i <;> cases j
  all_goals first
    | exact False.elim hi
    | exact (maps Z U a f p).eval_total (C.highRoad ..) (C.read_map f p) x
    | exact (maps Z U a f p).eval_total (a.laneRoad ..) (C.read_map f p) x
theorem hum_travel (hi : Bare i) (f : C.Arrow i j) p x :
    hum Z U i hi ((maps Z U a f p).travel ((Z.desk U j).q.of x)) =
      C.D.sc.stPull (C.label f) (C.high.v C.d (faceRead Z U j) x) := by
  erw [Desk.Maps.travel_of,hum_of,← (faceRead_rat Z U a).v_comp]
  rw [C.D.sc.stPull_v (C.label f) (faceRead_rat Z U a)
    (C.D.sc.translate_apply (C.label f) (faceRead_rat Z U a))]
  rw [← ((C.D.sc.translate_rat (C.label f) (faceRead_rat Z U a))).v_move C.d
    ((C.sub f).wireMove p)]
  congr 2
  exact AlgHom.ext (faceRead_road Z U a hi f p)

theorem hum_nat (hi : Bare i) (hj : Bare j) (f : C.Arrow i j) p x :
    hum Z U i hi ((maps Z U a f p).travel x) =
      C.D.sc.stPull (C.label f) (hum Z U j hj x) := by
  induction x using (Z.desk U j).q.denseRange_of.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih y => rw [hum_travel Z U a, hum_of]
end

/-- Density input on unary chart. -/
def LeftDense (C : Canvas k) : Prop :=
  DenseRange (C.high.v C.d (R := C.pit left) (C.read left))

theorem sounded [Pinching k] (h : Z.Placed U) (b : LeftDense C) :
    (tune Z U a).Sound where
  norm z x := by
    change ‖C.D.sc.stPull z x‖ ^ 2 = _
    rw [C.D.sc.norm_stPull,mul_pow,Real.sq_sqrt (scale_pos z).le]
  one := C.D.sc.stPull_one
  mul := C.D.sc.stPull_mul
  natural := hum_nat Z U a
  independent {i} hi := by
    have := stableDesk Z U hi
    cases i
    · exact (Z.desk U left).inner_travel
    · exact (Z.desk U (mid _)).inner_travel
    · exact False.elim hi
  dense {i} hi := by
    have := stableDesk Z U (show Bare left from trivial)
    have m := ((Z.desk U left).scalar_criterion_of
      (h.equipped _).features C.unary.strict b).dense
    let f : C.Arrow i left :=
      Shape.arrow C.K (by cases i <;> exact hi) 1 1
    let p : C.Plan f := (C.trans f).plan
    apply m.mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,((house Z U a).jump f p).mem ⟨x,hx⟩,
      (hum_nat Z U a hi (show Bare left from trivial) f p x).trans (C.D.sc.stPull_one _)⟩
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
