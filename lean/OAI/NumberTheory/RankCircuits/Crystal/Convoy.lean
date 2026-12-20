/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Fleet
public import OAI.NumberTheory.RankCircuits.Crystal.Tether
public import OAI.NumberTheory.RankCircuits.Pool.Flags
public import OAI.NumberTheory.RankCircuits.Flags.Move

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA

open Growth HX Classical
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj
variable [PlaceAPI]
variable (z : Station)
variable {s t : Slot} {p : HPrime} {w w' : z.Cabs}

abbrev headCar (s t : Slot) (w : z.Cabs) (p : HPrime) :
    (z.lensObj .lo s t p).Aut :=
  z.lensDrive (HitSide.lo.low s t p) (HitSide.lo.high s t p) p w

@[legal] theorem legal_headCar : Legal z.headCar := by unfold headCar; legal

/-- Drive the pool (raw). -/
def convoy (s t : Slot) (w : z.Cabs) : (z.pool s t).Aut :=
  Iso.fleet fun i => z.headCar s t w (ival i)

@[legal] theorem legal_convoy : Legal z.convoy := by unfold convoy; legal

variable (r : ∀ p ∈ z.hits s t, ¬ z.k.Ram p)
include r

omit [PlaceAPI] in
lemma road_hit (hp : p ∈ z.hits s t) :
    z.Road (HitSide.lo.low s t p) (HitSide.lo.high s t p) p :=
  ⟨z.hits_pairing hp,r _ hp⟩

lemma convoy_one : z.convoy s t 1 = 1 :=
  Iso.fleet_one fun i => z.lensDrive_one (z.road_hit r (z.mem_hits_ival i))

lemma convoy_mul (h : ∀ p ∈ z.hits s t, w.Ignites p)
    (g : ∀ p ∈ z.hits s t, w'.Ignites p) :
    z.convoy s t (w*w') = z.convoy s t w * z.convoy s t w' := by
  apply Iso.fleet_mul
  intro i; have hp := z.mem_hits_ival i
  exact z.lensDrive_mul (z.road_hit r hp) (h _ hp) (g _ hp)

lemma convoy_congr (h : ∀ p ∈ z.hits s t, w.Ignites p)
    (g : ∀ p ∈ z.hits s t, w'.Ignites p)
    (e : ∀ p ∈ z.hits s t, ∀ i : z.k.Iris, i.p = p → ∀ σ, w i σ = w' i σ) :
    z.convoy s t w = z.convoy s t w' := by
  unfold convoy; congr 1
  funext i; have hp := z.mem_hits_ival i
  exact z.lensDrive_congr (z.road_hit r hp) (h _ hp) (g _ hp) (e _ hp)

omit r in
lemma poolLowCut_tether (hp : p ∈ z.hits s t) (hr : ¬ z.k.Ram p)
    {a : (z.X s).Aut} (h : z.Tether s p a w) (U) :
    z.poolLowCut hp (a.image U) = (z.headCar s t w p).image (z.poolLowCut hp U) := by
  let T := HitSide.lo.high s t p
  have g : z.Pairing s T p 1 := z.hits_pairing hp
  change (z.loOn s T s p).image _ =
    (z.lensDrive s T p w).image ((z.loOn s T s p).image _)
  rw [g.loOn_self]
  exact h.lo ⟨g,hr⟩ _

omit r in
lemma poolLowCut_tether_map (hp : p ∈ z.hits s t) (hr : ¬ z.k.Ram p)
    {a : (z.X s).Aut} (h : z.Tether s p a w) (X) :
    (z.poolLowCut hp).map (a.move X) = (z.headCar s t w p).move ((z.poolLowCut hp).map X) := by
  apply HX.Obj.Flag.ext; intro t; exact z.poolLowCut_tether hp hr h (X.cut t)

lemma poolLow_tether {a : (z.X s).Aut} (h : ∀ p ∈ z.hits s t, z.Tether s p a w) (X) :
    (z.poolLow s t).map (a.move X) = (z.convoy s t w).move ((z.poolLow s t).map X) := by
  apply HX.Obj.Flag.ext; intro v
  rw [Iso.cut_move, CutMap.cut_map, CutMap.cut_map, Iso.cut_move, poolLow_eq, poolLow_eq,
    convoy,Iso.fleet_image_pi _ ?_]
  on_goal 2 => legal
  congr 1
  funext i; have g := z.mem_hits_ival i
  exact z.poolLowCut_tether g (r _ g) (h _ g) _

lemma poolHigh_tether {a : (z.X t).Aut} (h : ∀ p ∈ z.hits s t, z.Tether t p a w) (X) :
    (z.poolHigh s t).map (a.move X) = (z.convoy s t w.hiToLo).move ((z.poolHigh s t).map X) := by
  apply HX.Obj.Flag.ext; intro v
  rw [Iso.cut_move, CutMap.cut_map, CutMap.cut_map, Iso.cut_move, poolHigh_eq, poolHigh_eq,
    convoy,Iso.fleet_image_pi _ ?_]
  on_goal 2 => legal
  congr 1
  funext i; have g := z.mem_hits_ival i
  exact (h _ g).hi (z.road_hit r g) (z.hits_high g) (HitSide.lo.high_sub ..).le _

end Station
end OAI.NumberTheory.RankCircuits.Square
