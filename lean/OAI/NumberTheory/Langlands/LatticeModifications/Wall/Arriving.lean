module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Measurement

/-!
# Reading on strings
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

namespace Scene

lemma strings_surjective : Function.Surjective (Framed.strings (C := C)) := by
  intro x
  choose y hy using fun i => Tags.Framed.string_surjective (x i)
  exact ⟨y, funext hy⟩

end Scene

variable {O : Layer S} {T : Trait S} {D : Setting R}

namespace Model
variable (M : Model O T) (r : Reading D O) (t : unitBall F.K)

/-- A reading of a site, agreeing across choices of frame. -/
def Reads (x : C.Strings) (d : D.Stone) (m : VDivR M.farm.param →ₗ[ℝ] ℝ) : Prop :=
  ∀ y : C.Framed, y.strings = x → M.measure r t y.pilot d = m

open Classical in
def read (x : C.Strings) (d : D.Stone) : VDivR M.farm.param →ₗ[ℝ] ℝ :=
  if h : ∃ m, M.Reads r t x d m then h.choose else 0

variable {M r t}

lemma read_eq {x : C.Strings} {d : D.Stone} {m}
    (h : M.Reads r t x d m) : M.read r t x d = m := by
  obtain ⟨y,rfl⟩ := Scene.strings_surjective x
  have e : ∃ m, M.Reads r t y.strings d m := ⟨_,h⟩
  rw [read,dite_eq_left e, ← e.choose_spec y rfl]
  exact h y rfl


variable (M r t)

lemma reads_smul (x : C.Strings) (d : D.Stone) (j : R.JAll) (m) :
    M.Reads r t (j • x) d m ↔ M.Reads r t x (MulOpposite.op j • d) m := by
  constructor
  · intro h y hy
    rw [← measure_smul,← Scene.Framed.pilot_smul]
    exact h _ (by rw [Scene.Framed.strings_smul,hy])
  · intro h y hy
    have e := h (j⁻¹ • y) (by rw [Scene.Framed.strings_smul,hy,inv_smul_smul])
    rwa [← measure_smul, Scene.Framed.pilot_smul,smul_inv_smul] at e

lemma read_smul (x : C.Strings) (d : D.Stone) (j : R.JAll) :
    M.read r t (j • x) d = M.read r t x (MulOpposite.op j • d) := by
  by_cases h : ∃ m, M.Reads r t (j • x) d m
  · obtain ⟨m,e⟩ := h
    rw [read_eq e,read_eq ((reads_smul ..).mp e)]
  · rw [read,dite_eq_right h,read,dite_eq_right (by simpa only [← reads_smul])]
end Model


variable {r : Reading D O} {t : unitBall F.K} {p : Pilot S F} {d : D.Stone}

lemma Reading.Arrived.lift {x} (hx : r.Arrived t p d x)
    {q : S.inputs F.ring} {a : S.Actor ⊤ F.ring} (ha : a.Fits q) (hq h) :
    r.Arrived t (p.act ha hq) d (O.lift _ (Actor.lower le_top a) x (ha.lower _) h) where
  param := by rw [O.t_lift,hx.param]
  data := by
    rw [O.base_lift,hx.data]
    exact (ha.forget_act ..).symm
  pick := by
    have ha' : (Actor.map F.red a).Fits 0 := by rw [← hq]; exact ha.map _
    rw [O.map_lift]
    change _ = O.spIncl.app (r.pick (p.badge.act _ ha').inspector d)
    rw [Badge.act_inspector, ← r.reframe]
    exact O.lift_congr hq (Actor.lower_map ..).symm hx.pick

namespace Model

variable {M : Model O T}

lemma Arrived.flexLift {x} (hx : M.Arrived r t p d x)
    {N : Precision S} (s : M.FlexLift N) {e : S.inputs F.ring} {a : S.Actor ⊤ F.ring}
    (ha : a.Fits (T.adjust N (M.flexBase.app x) e)) (hq) :
    M.Arrived r t (p.act ha hq) d (s.lift x e (Actor.lower le_top a) (ha.lower _)) := by
  rw [Arrived,s.over]
  exact Reading.Arrived.lift hx ..


namespace Arrived

variable {x} (hx : M.Arrived r t p d x)

/-- Reduction as a root point, in particular with chosen observation and marking. -/
def root : RootPt M.special R.home :=
  ⟨p.badge,
    ⟨(M.space.map F.red x, r.pick p.badge.inspector d),
      (M.map.naturality ..).trans (Reading.Arrived.pick hx)⟩,
    (r.base p.badge.inspector d).symm⟩

lemma mem_event : d ∈ hx.root.event r := rfl

include hx in
lemma specialize :
    M.flexBase.app (M.space.map F.red x) = (0 : R.Coord R.home) := by
  rw [flexBase,AG.Space.comp_app, M.map.naturality,Reading.Arrived.pick hx]
  exact (r.pick _ _).property

lemma root_flexLift
    {N : Precision S} (s : M.FlexLift N) {e : S.inputs F.ring} {a : S.Actor ⊤ F.ring}
    (ha : a.Fits (T.adjust N (M.flexBase.app x) e)) (hq) :
    (hx.flexLift s ha hq).root =
      hx.root.act (Actor.map F.red a) (by rw [← hq]; exact ha.map _) := by
  refine RootPt.ext rfl ?_
  have inj : Function.Injective (fun y : M.special.space R.home => M.spIncl.app y) := by
    intro y z h
    exact Subtype.ext (Prod.ext h (Subtype.ext
      (y.property.symm.trans ((congrArg M.map.app h).trans z.property))))
  apply inj
  change M.space.map F.red (s.lift x e _ _) = M.act.act _ (M.space.map F.red x) _
  rw [s.natural, s.special _ _ _ _ hx.specialize]
  refine M.act.act_congr ?_ rfl
  rw [Actor.lower_lower, Actor.lower_map]

end Arrived

/-- Basic geometric properties of model readings at one activation. -/
structure Calibrated (M : Model O T) (r : Reading D O) (t : unitBall F.K) (C : Scene S F) : Prop where
  pos : 0 < -Real.log ‖t‖
  unique (p : _) (d : _) : ∃! x, M.Arrived r t p d x
  reads (y : C.Strings) (d : _) : M.Reads r t y d (M.read r t y d)

lemma Calibrated.read_spec (cal : M.Calibrated r t C) {x} (y : C.Framed)
    (hx : M.Arrived r t y.pilot d x) :
    M.read r t y.strings d = (-Real.log ‖t‖) • (hx.touch cal.pos).eval :=
  (cal.reads _ _ y rfl).symm.trans (measure_spec cal.pos (cal.unique ..) hx)

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

