/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Glide
public import OAI.NumberTheory.RankCircuits.Collision.Mark
public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Seams

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)

namespace Collision.Stage

omit [PlaceAPI] in
abbrev actor {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (s : Stage V) : Ballet.Spin V :=
  ⟨s.y,s.run⟩

end Collision.Stage

namespace Assembly.Cab

/-- Concrete SK play in cab. -/
abbrev showPlay (d : Recipe) (q : Strip) (ε : ℝˢ) (y x : HParam) (s : Slot) :
    Ballet.Play d q ε (z.main.X s) where
  b := F.board s
  P := z.main.rampX s
  y := (F.stage ε y s).actor
  x := (F.stage ε x s).actor
  M j := F.mark d q j ε s

variable {s : Slot} {ε : ℝˢ} {y x : HParam}

lemma actor_packs (h : Spot ε y s) :
    (F.stage ε y s).actor.Packs (F.board s) (z.main.rampX s) (z.main.G.res gS.v) where
  wrap := (F.sound h).ys.wrapped (F.venue h.good)
  at_zero := F.run_zero (by trop only [h.good]) _ _
  parcel w hw := by
    have t := ((F.sound h).run hw).parcel (F.venue h.good)
    simp only [Stage.mix_const, show icomp w (iid lane) = w by standardize; rfl] at t
    exact t
  trace u _ := by
    simp only [Stage.run, Flag.ntr_eq, Flag.smul_eq, Iso.tr_move]
  neutral u _ := by
    change (z.main.rampX s).npair ((F.stage ε y s).run _) ≺ 1
    rtrop only [F.run_neutral h (iconst lane u)]


lemma showPlay_packs (d q) (hy : Spot ε y s) (hx : Spot ε x s) :
    (F.showPlay d q ε y x s).Packs (z.main.G.res gS.v) where
  box := (F.sound hy).box
  wrap := (F.sound hy).Ps.wrapped (F.venue hy.good)
  y := F.actor_packs hy
  x := F.actor_packs hx

lemma showPlay_vote (d q x j) :
    (F.showPlay d q ε y x s).vote j =
      (F.stage ε y s).vote d q j ε (iid lane) := rfl

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
