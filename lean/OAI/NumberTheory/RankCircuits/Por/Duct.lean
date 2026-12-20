/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Baton
public import OAI.NumberTheory.RankCircuits.Por.Tube
public import OAI.NumberTheory.RankCircuits.Assembly.VolMap
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Taxi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

section
omit [PlaceAPI]
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {X : C.Obj} {Y : D.Obj}

/-- Normalized contractive, preserves trace. -/
structure Dye (f : CutMap X Y) : Prop where
  tail (A B t) : (f.map A).ntail (f.map B) t ≤ A.ntail B t
  trace (A) : (f.map A).ntr = A.ntr

namespace Dye
variable {f : CutMap X Y}

lemma gentle (d : Dye f) : Gentle f := fun A B t => by trop [d.tail A B t]

lemma dist (d : Dye f) (A B) : (f.map A).nd (f.map B) ≤ A.nd B := by
  apply le_of_sq_le_sq _ (by trop)
  rw [← tails_zero, ← tails_zero]
  gcongr
  all_goals first | apply d.tail | trop


lemma of_homothetic {k} (h : f.Homothetic k) (p : 0 < k)
    (x : X.volumeUnit = X.dim) (y : Y.volumeUnit = Y.dim) : Dye f := by
  have v : Y.volumeUnit = k * X.volumeUnit := by
    simpa [x,y] using h.dim ⊤
  constructor
  · intro A B t
    exact Arena.Pt.tail_le_of_owe_le (f.map A).unitPt (f.map B).unitPt A.unitPt B.unitPt t
      (fun _ _ => h.nowe v ..)
  · intro A
    rw [Flag.ntr_eq,Flag.ntr_eq,h.tr,v,mul_div_mul_left _ _ p.ne']

end Dye
end

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

abbrev dye (a h) := z.main.barDye a S.has .canon (z.main.G.res h)
lemma dye_eq (a h A) :
    z.main.barDy a r.p .canon (z.main.G.res h) A = (S.dye a h).map A :=
  Curve.Bundle.barDy_eq (z.main.home a .canon) _ _ S.has

variable (ha : r.Tag ε i a) (H : Size h ε)

lemma dye_base : (S.dye a h).map (S.cold a) = (S.bar ha H).base :=
  (S.dye_eq ..).symm

include ha H in
lemma dyed : Dye (S.dye a h) :=
  .of_homothetic (z.main.barDye_homothetic S.has (S.pos H).le (S.below H) .canon)
    (S.pos H) (S.choir (S.sector ha)).volume (S.bar ha H).volume


lemma taxi {x} (l : x ≼ 1) :
    (S.land ha).Taxi (F.glide a (angle a ε x)) (S.strike (S.root ha).deck i 2 x) := by
  have d : (S.root ha).deck.retag (std (-i)) = (S.land ha).deck := by
    dsimp only [root]
    rw [← Deck.retag_add,show std i + std (-i) = 0 by standardize; simp,Deck.retag_zero]
  rw [strike,Cab.strike,d,show angle a ε x = x*S.unit i by rw [angle,S.unit_eq ha]]
  exact (S.land ha).taxi_swing_const _ Pas.vol_volLong (by trop [S.unit_size i,S.e])

lemma dye_wave {x} (l : x ≼ 1) :
    (S.dye a h).map (S.wave a x) = (S.bar ha H).run (Token.tap i x l) := by
  let j := Token.tap i x l
  have e : z.main.dyHome a r.p .canon (S.wave a x) =
      (S.act (S.root ha).deck j).move (S.root ha).flag :=
    (S.taxi ha l).dy (S.cold a)
  ext1 t
  rw [← S.dye_eq]
  change (r.into z.main a h).image
    ((z.main.dyHome a r.p .canon (S.wave a x)).cut t) =
      ((S.barM ha h).run j).cut t
  rw [e,Iso.cut_move,← Hom.image_comp,(S.across_act (S.inlet ha h).link j).eq,
      Hom.image_comp,Machine.run_cut]
  rfl


lemma bar_speed {x} (l : x ≼ 1) :
    (S.bar ha H).speed (Token.tap i x l) ≤ ((S.wave a x).nd (S.cold a))^2 := by
  rw [Body.speed,← S.dye_wave ha H,← S.dye_base]
  exact pow_le_pow_left₀ (by trop) ((S.dyed ha H).dist ..) _
