/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Grip
public import OAI.NumberTheory.RankCircuits.Assembly.Sled
public import OAI.NumberTheory.RankCircuits.Assembly.SkiPass

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq St SQ

variable {ε : ℝˢ} (q : Strip)
local notation "ι" => z.main.G.ofReal
local notation "s" => q.slot ε
local notation "e" => z.main.G.res ε
local notation "μ" => z.main.G.res (Slot.mu (q.slot ε))

local notation "V" => z.main.X (q.slot ε)
local notation "cap" => 20 * deskScale.v

namespace Cab
variable {F : Cab z} {G : Gear z.rankR}
local notation "X" => fun v => F.lamp (q.slot ε) (std (G.east v))
local notation "Y" => fun v => F.land (Slot.mu (q.slot ε)) (Param.y v)
local notation "S" => F.move (q.slot ε) ε (std (G.east 0))


local notation "body" => z.torque.body (q.slot ε) 0

variable [Passage] [PassagePlus]
variable (d : Recipe)

/-- Exchange comparator without marker. -/
lemma unmarked (f : F.Flight ε) (h : F.Hoard G G.v ε) (h₀ : F.Hoard G 0 ε)
    (A : (V).Flag) (n : A.Nudged ((Y) 0) (q.grip ε)) :
    Capped (tally G ε ((X) 0) (S) ((Y) 0) A)
      (-(G.g * (q.hor/q.vol)) + 2 * overhead z * q.loss d) := by
  have pace := f.pace
  have hs := pace.site q
  have dawn := F.dawn_ret (ns_std (Param.y 0))
  have y : ((Y) 0).box amplitude := F.land_box ..
  have b : A.box (cap) := (n.box y).mono (by trop only [q.grip_bounds pace])
  by_cases m : deskScale.Mod ((body).dg A).val
  · have charge := q.charge_grip pace d (by linarith [(over_bounds z).1]) (q.waste_tax pace d)
      (ski_transfer hs (q.grip_pos pace) (q.grip_mod pace) dawn A n m)
    refine ((sled q f h h₀ A b).add charge).down (AlmostLE.of_le (le_of_eq ?_))
    rw [tally,rating,rating]
    change _ = _ + ((body).dg A - (body).dg ((Y) 0) -
      ((z.main.sec (s).mu).dg A - (z.main.sec (s).mu).dg ((Y) 0))) / μ / (e)^2
    unfold Setup.energy sectionCost
    ring

  have mp := ski_upper hs A (b.fits (by trop only))
  have my : deskScale.Mod ((body).dg ((Y) 0)).val := ski_mod hs dawn
  have ny := (y.fits (g:=deskScale) (by trop only)).nd
    ((F.lamp_box s (ns_std (G.east 0))).fits (by trop only))
  have na := (b.fits (g:=deskScale) (by trop only)).nd
    ((F.move_box s ε (ns_std (G.east 0))).fits (by trop only))
  have c (x : ℝ) : deskScale.Mod (ι x).val := by rtrop only
  refine AlmostLE.of_le ?_
  rw [tally,rating,rating, Setup.energy, Setup.energy]
  change _ ≤ ι _
  rtrop -triggers only [denomination (z:=z) pace q,VF.edge_v (show deskScale ≤ z.main.G by trop only),
    my,m,mp,ny,na,c G.m,c (-(G.g * (q.hor/q.vol)) + 2 * overhead z * q.loss d)]
