/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Ticket
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Across

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)


omit [PlaceAPI] in
lemma Collision.move_fixed {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
    {X : V.Flag} {a : V.Aut} (h : X.Via a.hom X) : a • X = X := by
  rw [Flag.smul_eq]
  ext1 t
  rw [Iso.cut_move]
  exact Sub.eq_of_le_of_dim_ge (h t) (a.dim_image _).ge

namespace Assembly.Cab

lemma turn_across {s t : Slot} {f : z.main.X s ⟶ₕ z.main.X t}
    (h : CabinLink z f) (w) : Across f (F.turn s w) (F.turn t w) :=
  h.swing F.torch _ _

variable {s : Slot} {p : HParam} {ε : ℝˢ}

lemma turn_ramp (hs : z.main.Live s) (w) :
    F.turn s w • z.main.rampX s = z.main.rampX s :=
  have k := z.main.rampX_follows hs
  move_fixed (k.via k (fun r _ =>
    Stairs.move_ker (F.turn_across (link_res z hs (s.thin_le r)) w).eq))

lemma base_neutral (h : Spot ε p s) :
    gS.Tiny ((z.main.rampX s).pair (F.base ε p s)) := by
  rw [F.base_eq h.eps, Flag.pair_comm, Flag.scale_pair, Flag.pair_comm]
  have hs := h.good
  have h0 : pin.Tiny ((z.main.rampX s).pair (F.lamp s p)) :=
    dawn_neutral (F.dawn_ret h.ns) (by trop)
  rtrop only [h.eps,h0]


lemma run_neutral (h : Spot ε p s) (w) :
    gS.Tiny ((z.main.rampX s).npair ((F.stage ε p s).run w)) := by
  rw [Flag.npair_eq]
  change gS.Tiny ((((z.main.rampX s).pair (F.turn s w • F.base ε p s)) / _ : z.main.G.R))
  rw [← F.turn_ramp (s := s) (by trop only [h.good]) w, Flag.smul_eq, Flag.smul_eq,
    Iso.pair_move]
  have room := (F.venue h.good).toRoom
  rtrop only [room.lower, room.unit_eq,F.base_neutral h]

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
