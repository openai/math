module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Placed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Hue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Send
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StableWire

/-!
# Trail tint of a placed unit
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool

open ArithmeticIntersections Arith Wires
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable [SecondCountableTopology T.K] [L.CoreScores] [L.Running]

/-- Any rational value lifts to some spool along one placement. -/
public theorem exists_placed {y : B.model.R} (hy : L.score.rat y) :
    ∃ (X : L.Spool) (f : X.End →ₐ[B.k] B.model.R), X.Placed f ∧
      ∃ x, f x = y := by
  have g := L.frame_good
  obtain ⟨w,a,rfl⟩ := g.toSound.cover y
  let j := g.toSound.place w
  let X := hard L (w.obj (W := L.wires))
  refine ⟨X,j.comp X.sendEnd,⟨j,Frame.Lands.of_word (F := L.frame) (f := j) w (fun _ => rfl),rfl⟩,
    KEnd.hom.symm (X.recv X a),?_⟩
  change L.frame.put w (KEnd.hom (X.sendEnd _)) = _
  erw [X.hom_sendEnd,RingEquiv.apply_symm_apply,X.send_recv X ((g.pres w).rat_iff.mp hy)]

variable {X : L.Spool} {f : X.End →ₐ[B.k] B.model.R}

public lemma Placed.rat_iff (h : X.Placed f) (x : X.End) :
    L.score.rat (f x) ↔ X.h.Rat X.h (KEnd.hom x) :=
  h.embeds.rat.trans (X.meter_rat x)


lemma Placed.depth_pool (h : X.Placed f) (x : X.End)
    (hx : X.h.Rat X.h (KEnd.hom x)) (w : L.Pt) :
    L.score.depth w (f x) = L.wires.score.depth w (X.send X (KEnd.hom x)) := by
  obtain ⟨j,hj,rfl⟩ := h
  have h := (hj.pres L.frame_good).depth w ((X.rat_send X _).mpr hx)
  rw [← X.hom_sendEnd,RingEquiv.symm_apply_apply] at h
  simpa only [X.hom_sendEnd] using! h

public lemma Placed.at_iff (h : X.Placed f) (x : X.End)
    (hx : X.h.Rat X.h (KEnd.hom x)) (w : L.Pt) :
    0 ≤ L.score.depth w (f x) ↔ X.h.StrictAt X.h w.toPoint (KEnd.hom x) := by
  rw [h.depth_pool x hx w, ← X.strictAt_send]
  exact ⟨fun z => ⟨(X.rat_send X _).mpr hx,z⟩, fun z => z.ok⟩

variable [B.R.Spot]

public lemma Placed.depth_compact (h : X.Placed f) (x : X.End)
    (hx : X.h.Rat X.h (KEnd.hom x)) (w : L.CompactPt) :
    L.score.depth w.pt (f x) = w.depth X.h X.h (KEnd.hom x) := by
  rw [h.depth_pool x hx,X.depth_send]


variable {p : L.ground.Pt → ℝ}

public lemma Placed.hue (h : X.Placed f) (x : X.End) :
    L.score.Hue (f x) p ↔ L.Trail X.h X.h p (KEnd.hom x) := by
  constructor
  · intro a
    have r := (h.rat_iff x).mp a.rat
    refine ⟨r,fun w hw => (h.at_iff x r w).mp (a.wand w ?_),fun w => ?_⟩
    · rintro ⟨⟨v,hv⟩,rfl⟩
      exact hw hv
    · rw [← h.depth_compact x r w]
      exact a.depth w
  · intro a
    refine ⟨(h.rat_iff x).mpr a.rat,fun w => (a.compact w).trans_eq
      (h.depth_compact x a.rat w).symm, fun w hw => ?_⟩
    exact (h.at_iff x a.rat w).mpr (a.wandering w (fun hk => hw ⟨⟨w,hk⟩,rfl⟩))


public lemma lift_sounds {v : B.model.Rˣ} {q}
    (hv : L.score.Sounds v p q) :
    ∃ (X : L.Spool) (u : X.Endˣ), X.Pos ∧
      L.Trail X.h X.h p (KEnd.hom u.val) ∧ L.Trail X.h X.h (-q) (KEnd.hom (u⁻¹).val) := by
  obtain ⟨X,f,h,x,e⟩ := exists_placed hv.1.rat
  obtain ⟨u,rfl⟩ := h.embeds.unit (x := x) (by rw [e]; exact v.isUnit)
  have hu : Units.map f.toMonoidHom u = v := Units.ext e
  rw [← hu] at hv
  exact ⟨X,u,h.pos,(h.hue _).mp hv.1,(h.hue _).mp hv.2⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool
