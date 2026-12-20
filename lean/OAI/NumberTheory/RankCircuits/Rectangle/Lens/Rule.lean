/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Twin
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Exchange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {z} {s t : Slot} {k : ℕˢ}

namespace Cell
lemma Lit.score_cross {c : z.Cell p} (l : c.Lit s) (t) :
    c.score t (c.tempo t * c.panes s) = z.ask p s := by rw [score_tempo,l.panes,ask]
end Cell

namespace Pairing
variable (h : z.Pairing s t p k) {d : z.Pulse p}
include h

lemma off_joint {c : z.Cell p} (l : ¬ c.Lit t) (u : z.Wind p) (x : z.yarn c) :
    x ∈ₗ u ◃ z.joint s t :=
  (Land.holds_inf.mpr ⟨z.ghost_all ((h.fit.lit c).not.mpr l) x,z.ghost_all l x⟩).mono
    (h.split.ghost_joint u)

lemma joint_vs {g : ℕˢ} (l : ∀ c : z.Cell p, c.Lit t →
    c.height (d c) * c.pitch t ≤ z.fare p g - (z.ask p s + z.ask p t)) :
    z.ballast g ◃ z.joint (p := p) s t ≤ z.gust d ◃ z.joint s t := by
  rw [pointwise]; intro c
  by_cases y : c.Lit t
  case neg => rw [point_mem]; exact fun _ _ => h.off_joint y _ _

  have f := h.fit
  have x := (f.lit c).mpr y
  specialize l c y
  rw [le_sub_iff_add_le,← c.score_nat,← x.score_cross t,← y.score_m,
      ← c.score_tempo t,← c.score_add,← c.score_add,c.score_le,← mul_add] at l
  astd with f y l; simp only [lane_reduce,zpow_natCast]
  exact Cabin.lock_coat (f.lt y) (by exact_mod_cast l)

lemma slits_u (l : ∀ c : z.Cell p, c.Lit t →
    z.ask p s + z.ask p t ≤ c.height (d c) * c.pitch t) :
    z.gust d ◃ z.plain s ≤ z.slit s t ∧ z.gust d ◃ z.plain t ≤ z.slit t s := by
  have f := h.fit
  rw [pointwise,pointwise,← forall_and]
  intro c
  by_cases y : c.Lit t
  case neg =>
    rw [point_mem,point_mem]
    exact ⟨fun _ _ => (z.ghost_all ((f.lit c).not.mpr y) _).mono (z.ghost_slit ..),
      fun _ _ => (z.ghost_all y _).mono (z.ghost_slit ..)⟩
  have x := (f.lit c).mpr y
  specialize l c y
  rw [← c.score_nat,← x.score_cross t,← y.score_m,← c.score_add,c.score_le,← mul_add] at l
  astd with f y l; simp only [lane_reduce]
  exact Cabin.slits_u (f.lt y) (by exact_mod_cast l)

lemma slit_u (l : ∀ c : z.Cell p, c.Lit t →
    c.height (d c) * c.pitch t ≤ z.ask p t - z.ask p s) :
    z.slit s t ≤ z.gust d ◃ z.plain s := by
  refine z.through_lit (z.ghost_wind_berth ..) (fun c x => ?_)
  have f := h.fit
  have y := (f.lit c).mp x
  specialize l c y
  rw [le_sub_iff_add_le,← c.score_nat,← x.score_cross t,← y.score_m,
    ← c.score_add,c.score_le] at l
  astd with f y l; simp only [lane_reduce]
  exact Cabin.slit_lo (f.lt y) (by exact_mod_cast l)

lemma slit_layer {w : Slot} (ws : w ≤ s) (e : w.I = s.I)
    (l : ∀ c : z.Cell p, c.Lit t →
      c.height (d c) * c.pitch t ≤ z.ask p t + z.ask p w - z.ask p s) :
    z.slit s t ⊓ z.ghost w ≤ z.gust d ◃ z.plain s := by
  refine z.through_lit (z.ghost_wind_berth ..) (fun c x => ?_)
  have f := h.fit
  have y := (f.lit c).mp x
  have j : c.Lit w := by astd with e x; rw [Atlas.Chip.Lit,e]; exact x
  specialize l c y
  rw [le_sub_iff_add_le,← c.score_nat,← x.score_cross t,← y.score_m,
    ← j.score_cross t,← c.score_add,← c.score_add,c.score_le] at l
  astd with f y l x e ws; simp only [lane_reduce]
  have i : (c.room w).m ≤ (c.room s).m := (c.room_part ws).elim
    (fun h => h ▸ Nat.zero_le _) (·.2)
  apply Cabin.slit_layer (f.lt y) (Atlas.Chip.same x e).1 i
  zify [i]
  rwa [mul_sub,← add_sub_assoc,sub_le_iff_le_add]
end Pairing

end Params
end OAI.NumberTheory.RankCircuits.Square
