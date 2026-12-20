/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Motorway
public import OAI.NumberTheory.RankCircuits.Flags.Pi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)


open HX.Obj

variable {s : Slot} (l : Low s)
variable {p : HPrime} (hp : z.Stop s p)
variable {u : Roving z.E} {A B : ActorMat z.E}
include l hp

lemma stop_fare :
    (s.t + (HitSide.lo.high s hiSlot p).t / p.num) * p.log ≤ z.main.fare p sealDepth := by
  rw [(HitSide.lo.high_sub ..).t]
  have e : s.t + hiSlot.t / p.num ≤ 4 * wickRatio ^ 2 := by
    have e : hiSlot.t / p.num ≤ wickRatio ^ 2 := by trop only [z.pool_hits_num l hp]
    linarith only [e,l.2.2.2.2, sq_nonneg wickRatio]
  rw [Params.fare,le_div_iff₀ (by trop),mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by trop)
  exact (mul_le_mul_of_nonneg_right e (by trop)).trans (by
    xtrop +cash only [sealDepth_window, show (z.main.n : ℝˢ) ≤ 2 * pencilWidth by trop only])

variable [PlaceAPI]

lemma stop_seal (hu : Poised p u) (h : Seal p u A B) :
    z.main.headCar s hiSlot (Cab.vert (z.mainActor B)) p *
      z.main.headCar s hiSlot (z.mobile u) p =
    z.main.headCar s hiSlot (Cab.vert (z.mainActor A)) p :=
  z.lensDrive_seal (z.main.road_hit (z.stop_unram l) hp) (z.stop_harbor l hp)
    (by change (s.t + _) * _ ≤ₐ[_] _; trop only [z.stop_fare l hp]) hu h

lemma stop_tether {r} (hr : z.main.Live r) (h : Varnish z.E A) :
    z.main.Tether r p (z.stagePilot r A) (Cab.vert (z.mainActor A)) :=
  z.tether_stagePilot hr (z.main.hits_has hp) (z.stop_unram l _ hp) (z.stop_harbor l hp) h

variable (X Y : (z.main.X s).Flag)
omit l hp

def fareOver (hp : z.Stop s p) (w : z.main.Cabs) : z.main.G.R :=
  ((z.main.headCar s hiSlot w p).move ((z.main.poolLowCut hp).map X)).over
    ((z.main.poolLowCut hp).map Y)

include l hp in
lemma fareOver_seal (hu : Poised p u) (h : Seal p u A B) :
    z.fareOver X Y hp (z.mobile u) =
    ((z.main.poolLowCut hp).map ((z.stagePilot s A).move X)).over
      ((z.main.poolLowCut hp).map ((z.stagePilot s B).move Y)) := by
  rw [z.main.poolLowCut_tether_map hp (z.stop_unram l _ hp)
      (z.stop_tether l hp (z.main.hits_low hp) h.1),
    z.main.poolLowCut_tether_map hp (z.stop_unram l _ hp)
      (z.stop_tether l hp (z.main.hits_low hp) h.2.1),
    ← z.stop_seal l hp hu h, Iso.move_mul, Iso.over_move]
  rfl

lemma fareOver_sum (w : z.main.Cabs) :
    ((z.main.convoy s hiSlot w).move ((z.main.poolLow s hiSlot).map X)).over
      ((z.main.poolLow s hiSlot).map Y) =
    Scale.sum fun i : z.main.hitIdx s hiSlot =>
      z.fareOver X Y (z.main.mem_hits_ival i) w := by
  have e : (z.main.poolLow s hiSlot).map Y = Flag.pi
      (fun i : z.main.hitIdx s hiSlot => (z.main.poolLowCut (z.main.mem_hits_ival i)).map Y) :=
    HX.Obj.Flag.ext fun _ => rfl
  have f : (z.main.convoy s hiSlot w).move ((z.main.poolLow s hiSlot).map X) =
      Flag.pi (fun i : z.main.hitIdx s hiSlot =>
        (z.main.headCar s hiSlot w (ival i)).move
          ((z.main.poolLowCut (z.main.mem_hits_ival i)).map X)) := by
    apply HX.Obj.Flag.ext; intro t
    rw [Iso.cut_move,CutMap.cut_map,z.main.poolLow_eq,Station.convoy,Iso.fleet_image_pi _ ?_]
    · rfl
    · legal
  rw [f,e,Flag.over_pi]
  rfl

end OAI.NumberTheory.RankCircuits.Archive
