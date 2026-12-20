/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Glide
public import OAI.NumberTheory.RankCircuits.Collision.Refold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)


namespace Assembly.Cab
variable {ε : ℝˢ} {p : HParam} {s t : Slot}

private lemma via_link (h : Spot ε p s) {f : z.main.X s ⟶ₕ z.main.X t}
    (l : CabinLink z f)
    (P : (z.main.rampX s).Via f (z.main.rampX t))
    (y : ∀ u, f.image ((F.lamp s p).cut u) ⊆ₐ[gS] (F.lamp t p).cut u) :
    Stage.Link gS (F.stage ε p s) f (F.stage ε p t) where
  ys := by
    change Hears _ (F.base _ _ _) _ (F.base _ _ _)
    rw [F.base_eq h.eps, F.base_eq h.eps]
    have fit := dawn_fits (F.dawn_ret h.ns)
    exact (hears_of_cut (by trop) (fit s) (fit t) (fun u => (y u).tiny)).scale h.eps.2.2
  Ps := .via P
  turn := fun _ _ => F.turn_across l _
  mask := fun _ => l.seat ((LoadsMat.of_limited (by rw [zHt_mask]; trop)).inf F.air.mix)

private lemma stableLamp (h : Spot ε p s) (u) :
    z.main.Stable s gS ((F.lamp s p).cut u) :=
  ((F.dawn_ret h.ns).stable (by trop only [h.good]) _).weaken (by trop)

lemma stage_rad (h : Spot ε p s) (r) :
    Stage.Link gS (F.stage ε p s) (z.main.rad s r) (F.stage ε p s) :=
  have hs : z.main.Live s := by trop only [h.good]
  via_link F h (link_rad z hs r) (z.main.rampX_rad hs r)
    (fun u => (stableLamp F h u).split r)


lemma stage_scalar (h : Spot ε p s) {c}
    (hc : gS.Mod (z.main.price (z.main.scalar c))) :
    Stage.Link gS (F.stage ε p s) (z.main.ver s (z.main.scalar c)) (F.stage ε p s) :=
  have hs : z.main.Live s := by trop only [h.good]
  have ha : z.main.Cheap (z.main.scalar c) := by trop
  via_link F h ⟨hs,hs,fun hb => (z.main.br_scalar_comm hs ha hb).symm⟩
    (z.main.rampX_ver hs ha) (fun u => (stableLamp F h u).scalar c hc)

private lemma lamp_res (h : Spot ε p s) (ht : t.Good gS) (e : t ≤ s) (u) :
    (z.main.res s t).image ((F.lamp s p).cut u) = (F.lamp t p).cut u :=
  (F.dawn_ret h.ns).res (by trop only [h.good]) (by trop) e _

lemma stage_res (h : Spot ε p s) (ht : t.Good gS) (e : t ≤ s) :
    Stage.Link gS (F.stage ε p s) (z.main.res s t) (F.stage ε p t) :=
  have hs : z.main.Live s := by trop only [h.good]
  via_link F h (link_res z hs e) (z.main.rampX_res hs e)
    (fun u => .of_le (lamp_res F h ht e u).le)


lemma stage_inc (h : Spot ε p s) (ht : t.Good gS) (e : Piece z.main t s) :
    Stage.Link gS (F.stage ε p t) e.inc (F.stage ε p s) := by
  refine via_link F ⟨h.eps, h.ns, ht⟩ ⟨e.live.mono e.le, e.live, e.inc_br⟩ e.inc_ramp ?_
  intro u
  rw [← lamp_res F h ht e.le, ← Hom.image_comp, e.inc_res]
  exact (stableLamp F h u).split.slice_le _ _

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
