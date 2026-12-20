module
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Channel
public import OAI.NumberTheory.ShaFiniteness.Initial.SendB
public import OAI.NumberTheory.RankCircuits.Rectangle.Vertical

/-!
# Slot images of multiplexed cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init.Play

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {u : Play} {s : Slot} {x : ℝˢ}

theorem lane_slot (hs : u.z.Live s) (i) :
    u.lane s.mu i = u.z.ver s (u.pane i) := by
  have h := u.z.ev_vx hs (u.pane_pass hs.mu i)
  rw [u.z.ev_self hs, Hom.id_comp, Hom.comp_id] at h
  exact h

namespace Channel

variable (C D : u.Channel)

theorem eval_mix (hs : u.z.Live s) (hx : u.z.Width x) :
    (u.z.ev s x).image (C.mix x) ≤ C.mix s.mu :=
  image_mux_le _ id
    (fun i => by rw [lane_slot hs]; exact u.z.ev_vx hs (u.pane_pass hx i))
    (fun i => (C.good i).ev hs hx)

def Wave (A : u.d.R) : Prop := ∀ ⦃s⦄, u.z.Live s →
  (u.z.ver s (u.send A)).image (C.mix s.mu) ≤ D.mix s.mu

theorem wave_of {A : u.d.R} (h : A.Rat u.d.n) (g : u.h.I → u.h.I)
    (e : ∀ i, D.band (g i) = C.band i)
    (pass : ∀ i, u.send A * u.pane i = u.pane (g i) * u.send A) :
    C.Wave D A := by
  intro s hs
  have k := u.send_cheap h
  unfold mix
  refine image_mux_le _ g (fun i => ?_) (fun i => ?_)
  · rw [lane_slot hs, lane_slot hs, ← u.z.ver_mul hs k (u.pane_pass hs.mu i).cheap,
      pass, u.z.ver_mul hs (u.pane_pass hs.mu _).cheap k]
  · rw [crop,crop,e]
    exact (C.good i).br hs ((u.z.cheapB_vert _).mpr k)

theorem wave_pure {A : u.d.R} (h : A.Rat u.d.n) (p : A.Pure) : C.Wave C A :=
  C.wave_of _ h id (fun _ => rfl) (u.send_pure_pane p)

theorem wave_gate (g : Gate) (e : ∀ i, D.band (u.h.move ★(g) i) = C.band i) :
    C.Wave D (Op.gate g) :=
  C.wave_of D (Op.rat_gate _) _ e (u.send_gate_pane g)

end Channel
end OAI.NumberTheory.ShaFiniteness.Init.Play
