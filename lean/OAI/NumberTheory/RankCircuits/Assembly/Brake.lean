/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Clasp

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq St SQ Collision Prism
variable {ε : ℝˢ} (d : Recipe) (q : Strip)
local notation "ι" => z.main.G.ofReal
local notation "s" => q.slot ε
local notation "e" => z.main.G.res ε
local notation "V" => z.main.X (q.slot ε)
local notation "body" => z.torque.body (q.slot ε) 0


namespace Cab

variable (F : Cab z) (r : Strut ε)

local notation "U" => F.brace d q ε
local notation "J" => F.ghost d q ε none

variable (G : Gear z.rankR)

local notation "X" => F.lamp (q.slot ε) (std (G.east 0))
local notation "Y" => F.land (Slot.mu (q.slot ε)) (Param.y 0)
local notation "S" => F.move (q.slot ε) ε (std (G.east 0))
local notation "μ" => z.main.G.res (Slot.mu (q.slot ε))
local notation "k" => q.grip ε


/-- Cost of recourse per loss unit. -/
def fuel (G : Gear z.rankR) :=
  2 * overhead z + 2 * coarseK z.E + G.m / 2 * (10*cushion G)

lemma fuel_nonneg : 0 ≤ fuel G := by
  cash [(over_bounds z).1,coarseK_pos z.E,G.hm,one_cushion G] unfold [fuel]

include r

lemma brake (rk : d.rank = true) (m : z.main.G.Mod (k))
    (B : (V).Flag) (b : B.Fits deskScale) :
    Capped ((((body).dg (Y) + (body).dg B) -
        ((body).dg (clasp m (Y) ((U).symm.move B)) +
          (body).dg (clasp m B ((U).move (Y)))))/μ/(e)^2)
      (2*coarseK z.E * q.loss d) := by

  apply q.charge_grip r.1 d (by linarith [coarseK_pos z.E]) (brace_pole d q F r rk)
  have slide {a b c : z.main.G.R}
      (h : a ≤ₐ[z.main.G.res z.torque.roof.h.v] b+c) :
      a - b ≤ₐ[z.main.G.res deskScale.v] c := by rtrop only [h]
  exact slide ((body).dg_exchange_iso (body) ((F.land_box ..).fits (by trop only))
    (b.up (by trop only)) (U) (q.grip_pos r.1) ((q.grip_mod r.1).mono (by trop only)))


lemma brake_near (R : (V).Flag)
    (n : (R.nd (F.resting d q ε none)).val ≺ ε) :
    R.nd ((J).move (Y)) ≺ e := by
  let L := F.lamp s (std (Param.y 0))
  change (R.nd ((J).move L)).val ≺ ε at n
  have l : gS.Tiny ((Y).nd L).val := F.land_lamp (by trop only [r.1.site q]) _
  have t := R.nd_triangle ((J).move L) ((J).move (Y))
  rw [Iso.nd_move,L.nd_comm] at t
  rtrop only [n,l,t,r,R.nd_nonneg ((J).move (Y))]

variable [Passage] [PassagePlus]

lemma marked (rk : d.rank = true) (f : F.Flight ε)
    (h : F.Hoard G G.v ε) (h₀ : F.Hoard G 0 ε)
    (R B : (V).Flag) (b : B.Fits deskScale) (n : B.Nudged R (k))
    (near : (R.nd (F.resting d q ε none)).val ≺ ε) :
    ∃ A, A.Nudged R ((k)+(k)) ∧
      Capped (F.score d q G ε none A B)
        (-(G.g * (q.hor/q.vol)) + fuel G * q.loss d) := by
  have m := (q.grip_mod r.1).mono (show deskScale ≤ z.main.G by trop only)
  refine ⟨clasp m B ((U).move (Y)),
    (clasp_nudge (q.grip_pos r.1).le m _ _).trans n, ?_⟩
  have u := unmarked q d f h h₀ _ (clasp_nudge (q.grip_pos r.1).le m _ ((U).symm.move B))
  have x := brake d q F r rk m B b

  have ep := (denomination (z:=z) r.1 q).2.1
  have kp : 0 < z.main.G.res (k) := by
    apply (div_pos_iff_of_pos_right ep).mp
    rw [q.grip_ratio r.1]
    exact (cast_lt ..).mpr (by linarith [q.store_pos])
  have c := (clasp_reserve q d (U) (J) m (one_cushion G) ep kp
    (q.grip_store r.1) (X) (Y) (S) B R (brace_y d q F r G) (brace_s d q F r G)
    (f.swept q G).step n (brake_near d q F r R near)).scale (b:=G.m/2) (by linarith [G.hm])
  rw [score,ending,ite_eq_left rk]
  change Capped (tally G ε ((J).move (X)) ((J).move (S)) _ _) _
  refine ((u.add x).add c).settle (AlmostLE.of_le <| le_of_eq ?_)
    (le_of_eq (by unfold fuel; ring))
  rw [show (EmbedStd.up (G.m/2) : z.main.G.R) = ι G.m / 2 by
    change ι _ = _; rw [cast_div,cast_ofNat]]
  unfold tally rating Setup.energy
  ring
