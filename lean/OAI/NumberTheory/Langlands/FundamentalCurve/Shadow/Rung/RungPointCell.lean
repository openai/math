module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungRat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial.DialSpeed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Point.PointArrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Orbit
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.ClearAt.ClearIso
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.LevelTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Dial readings on lifted wire arrows
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

open Dial

abbrev W (L : T.Level) (X : B.R.NG) := L.wire X

class Stations (L : T.Level) : Prop where
  acts : L.D.ActsPoint
  clear (p : L.Pt) (X Y : B.R.NG) : p.toPoint.ClearAt ((W L X).bip (W L Y))
  reads (p : L.Pt) {X Y : B.R.NG} {u} (hu : (W L X).Rat (W L Y) u) :
    Reads (speed p) (W L X) (W L Y) u
      (fun t => (s L).q p t (L.liftArrow u)) ((s L).depth p (L.liftArrow u))


variable {u : Mor (W L X).gen (W L Y).gen}


theorem lift_tan (p : L.Pt) :
    (s L).tan p (L.liftArrow u) =
      L.liftArrow ((W L X).map (W L Y) (p.toPoint.tan (W L X) (W L Y) u)) := by
  change L.arrowTan .. = _
  rw [Tower.Level.arrowTan,L.down_liftArrow]


theorem zero_rank (f : Mor X Y) : (s L).rank f = 0 ↔ f = 0 := by
  rw [rank,(len_faithful _).rk_eq_zero]
  exact Iff.rfl

private theorem rank_cell {p : L.Pt} (c : p.toPoint.ClearAt ((W L X).bip (W L Y)))
    (hu : (W L X).StrictAt (W L Y) p u) :
    (s L).rank ((s L).tan p (L.liftArrow u)) = (W L X).obsRank (W L Y) p u := by
  rw [lift_tan,rank_lift,Length.rk,← (W L X).fiber_range]
  exact ((W L Y).rank_fiber _).trans
    (p.toPoint.rk_tan (L.wire_neutral X) (L.wire_neutral Y) c hu)


open Classical in
theorem far_depth (p : L.Pt) (hp : ¬ IsCompact (MulAction.orbit L.Z p)) :
    (s L).depth p (L.liftArrow u) =
      if (W L X).StrictAt (W L Y) p u then
        if (s L).tan p (L.liftArrow u) = 0 then ⊤ else 0
      else ⊥ := by
  change L.arrowDepth .. = _
  rw [Tower.Level.arrowDepth, dite_eq_right hp,L.down_liftArrow]
  rfl

theorem far_q (p : L.Pt) (hp : ¬ IsCompact (MulAction.orbit L.Z p)) (t) :
    (s L).q p t (L.liftArrow u) = (W L X).obsRank (W L Y) p u := by
  change L.arrowQ .. = _
  rw [Tower.Level.arrowQ, dite_eq_right hp,L.down_liftArrow]


private theorem read_far (p : L.Pt) (hp : ¬ IsCompact (MulAction.orbit L.Z p))
    (c : p.toPoint.ClearAt ((W L X).bip (W L Y))) (hu : (W L X).Rat (W L Y) u) :
    Reads (speed p) (W L X) (W L Y) u
      (fun t => (s L).q p t (L.liftArrow u)) ((s L).depth p (L.liftArrow u)) := by
  simp only [far_q L p hp,speed_far hp]
  refine ⟨fun _ => rfl, ?_⟩
  rw [far_depth L p hp]
  split
  next h =>
    have z : (s L).tan p (L.liftArrow u) = 0 ↔ (W L X).obsRank (W L Y) p u = 0 := by
      rw [← zero_rank L,rank_cell L c h]
    split
    next k => constructor <;> simp [flat_const,h.eq,z.mp k]
    next k =>
      constructor
      · simp [h.eq]
      · intro t ht
        rw [flat_const,h.eq,← EReal.coe_neg]
        simp [ht]
      · intro t ht _
        exact iff_of_false (not_le.mpr (EReal.coe_pos.mpr ht)) (mt z.mpr k)
  next h =>
    have z : (W L X).obsDefect (W L Y) p u ≠ 0 := fun k => h ⟨hu,k⟩
    constructor <;> simp [flat_const,z]


theorem here_depth (x : L.CompactPt) (f : Mor X Y) :
    (s L).depth x.pt f =
      x.eval.depth (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f) :=
  x.wire_depth f

theorem here_q (x : L.CompactPt) (t) (f : Mor X Y) :
    (s L).q x.pt t f =
      x.eval.q (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f) t :=
  x.wire_q f t

section
variable [L.CompactLaws] [SlopeKit B.R] [EvalPointKit B.R] [Spot B.R]

theorem read_e (x : L.CompactPt)
    {v} {e : (B.compact v).Eval} (he : L.tangent e = x.point)
    (hu : (W L X).Rat (W L Y) u) :
    Reads (speed x.pt) (W L X) (W L Y) u
      (e.q (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map (L.liftArrow u)))
      (e.depth (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map (L.liftArrow u))) :=
  (tracks_based (L.horiz false).realize.toBasedAddMap (coherent_rate e)
    (by simpa only [one_mul] using speed_rate x he) hu).reads
      (reads_rate _ (ambient ((rat_lift L _).mpr hu)))

theorem stations (h : L.D.Structured) : Stations L := by
  have c (p : L.Pt) (X Y : B.R.NG) : p.toPoint.ClearAt ((W L X).bip (W L Y)) :=
    ((h.clear p).at_wire (bip X Y)).of_bundle_iso (L.H.obj.iso (L.wireBip X Y))
  refine ⟨h.acts,c,fun p X Y u hu => ?_⟩
  by_cases hp : IsCompact (MulAction.orbit L.Z p)
  · obtain ⟨x,rfl⟩ : ∃ x : L.CompactPt, x.pt = p := ⟨⟨p,hp⟩,rfl⟩
    simp only [here_q,here_depth]
    exact read_e L x (tangent_eval x) hu
  · exact read_far L p hp (c p X Y) hu

end

variable [Stations L] (p : L.Pt)

theorem obs_q (hu : (W L X).Rat (W L Y) u) (t) :
    (s L).q p t (L.liftArrow u) = (W L X).obsRank (W L Y) (speed p t) u :=
  (Stations.reads p hu).rank t

theorem obs_zero (hu : (W L X).Rat (W L Y) u) :
    (s L).q p 0 (L.liftArrow u) = (W L X).obsRank (W L Y) p u := by
  rw [obs_q L p hu,speed_neg _ le_rfl]


theorem strictAt_lift :
    (s L).StrictAt p (L.liftArrow u) ↔ (W L X).StrictAt (W L Y) p u := by
  by_cases hu : (W L X).Rat (W L Y) u
  · have h := (Stations.reads p hu).strict hu
    rw [speed_neg _ le_rfl] at h
    exact Iff.trans ⟨fun k => k.ok,fun k => ⟨(rat_lift ..).mpr hu,k⟩⟩ h.symm
  · exact iff_of_false (fun k => hu ((rat_lift ..).mp k.rat)) (fun k => hu k.rat)

theorem strict_lift :
    (s L).Strict (L.liftArrow u) ↔ (W L X).Strict (W L Y) u := by
  refine ⟨fun h => ⟨(rat_lift ..).mp h.rat, fun x => ?_⟩, fun h =>
    ⟨(rat_lift ..).mpr h.rat, fun a => ((strictAt_lift L a).mpr (h.strictAt _)).ok⟩⟩
  by_cases k : x.IsGeneric
  · rw [Point.isGeneric_iff] at k
    subst x
    exact Point.strict_generic ((rat_lift ..).mp h.rat)
  · exact (strictAt_lift L ⟨x,k⟩).mp (h.strictAt _)


variable {L p}

theorem exhibit (hf : (s L).StrictAt p f) :
    ∃ u, (W L X).StrictAt (W L Y) p u ∧ L.liftArrow u = f := by
  obtain ⟨u,-,rfl⟩ := hf.rat
  exact ⟨_,(strictAt_lift ..).mp hf,rfl⟩


theorem rank_tan (hf : (s L).StrictAt p f) :
    (s L).rank ((s L).tan p f) = (s L).q p 0 f := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  rw [obs_zero L p h.rat]
  exact rank_cell L (Stations.clear p X Y) h

theorem clear_strict (hf : (s L).Clear f) : (s L).Strict f := by
  obtain ⟨u,-,rfl⟩ := hf.rat
  have hi := (clear_lift ..).mp hf
  exact (strict_lift L).mpr ⟨hi.rat,fun x => x.probe.strictAt hi⟩

theorem clear_tan (hf : (s L).StrictAt p f) : (s L).Clear ((s L).tan p f) := by
  obtain ⟨u,-,rfl⟩ := exhibit hf
  rw [lift_tan,clear_lift]
  exact Bundle.integral_map ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
