/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Loom
public import OAI.NumberTheory.RankCircuits.Freeze.Weave
public import OAI.NumberTheory.RankCircuits.Harp.Harp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Keys


namespace Loom

variable {E : Env} {r : Rack} {u : Job E}
open Spectral

theorem play_render {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : Bichar G u.K) (perfect : χ.Perfect) (σ : Shift G (r.Actor u) Unit)
    (plot : r.ToneSpace u → G)
    (thread : G → r.Stroke u)
    (turn : ∀ z, Rack.actorShift (thread z) = σ.go z)
    (tone : ∀ p z, χ (plot p) z = Rack.hum (thread z) p)
    (f : G → u.K) :
    Rack.play (f ∘ plot) = render χ σ f := by
  classical
  ext i j
  rw [Rack.play_eq,render_eq]
  exact (@Shift.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (_) (_)) (r.pitch_perfect u) perfect
    (fun x => plot (i.1,x)) (fun z => thread z i.1) (fun x z => tone _ _)
    (fun _ => rfl) (fun z => by rw [Rack.strum_eq,turn])

theorem hum_sum_bridge {I : Type*} [Fintype I] (ρ : r.Row) (Γ : I → r.Cols)
    (p : r.ToneSpace u) (z : I → Grid u.d) :
    (u.bow.pi I) (fun i => Rack.oneRow ρ (Γ i) p) z =
      Rack.hum (∑ i, Rack.strikeCord (Rack.insertCord ρ (Γ i)) (z i)) p := by
  simp only [Bichar.pi_apply,Rack.oneRow,Rack.recall_bow]
  rw [Rack.hum,Finset.sum_apply,Bichar.sum_right]
  rfl

def readout (ρ : r.Row) (Γ : Fin E.r → r.Cols) (p : r.ToneSpace u) : Pad u :=
  fun i => Rack.oneRow ρ (Γ i) p

theorem castShuttle_tone (ρ : r.Row) (Γ : Fin E.r → r.Cols)
    (p : r.ToneSpace u) (z : Pad u) :
    threadTone u (readout ρ Γ p) z = Rack.hum (castShuttle ρ Γ z) p :=
  hum_sum_bridge ..

variable (a : StdDuet r) (Γ : Fin E.r → r.Cols)

def readouts (p : r.ToneSpace u) : Web u := fun i => readout (a.slot i) Γ p

theorem play_woven (f : Web u → u.K) :
    Rack.play (f ∘ readouts a Γ) = (reel a Γ).woven f := by
  apply play_render _ (web_perfect u) _ _
    (fun z => castShuttle (a.slot 1) Γ (z 1) + castShuttle (a.slot 0) Γ (z 0))
  · intro z; rw [Rack.actorShift_add]; rfl
  · intro p z
    rw [webTone_eq,readouts,readouts,castShuttle_tone,castShuttle_tone]
    unfold Rack.hum; rw [Pi.add_apply,Bichar.add_right,mul_comm]

theorem play_horizontal (f : Pad u → u.K) :
    Rack.play (f ∘ readout (a.slot 0) Γ) = (reel a Γ).horizontal f := by
  rw [← Reel.woven_h, ← play_woven]; rfl

theorem play_vertical (f : Pad u → u.K) :
    Rack.play (f ∘ readout (a.slot 1) Γ) = (reel a Γ).vertical f := by
  rw [← Reel.woven_v, ← play_woven]; rfl

theorem play_vertical_keys (f : Pad u → u.K) :
    Rack.play (f ∘ readout (a.slot 1) Γ) = mat (reel a Γ).action (f ∘ pad u) := by
  rw [play_vertical, Reel.mat_pad]


/-- A second key action; all slots now for spectroscopy. -/
def harp (ρ : r.Row) (β : Button E → r.Cols) : Action u (r.Actor u) where
  go x := roll ρ β x
  color _ := ()
  zero _ := by rw [roll_zero]; rfl
  add x y _ := by rw [roll_add]; rfl
  inv _ _ := rfl

def harpNotes (ρ : r.Row) (β : Button E → r.Cols) (p : r.ToneSpace u) : Board u :=
  fun i => Rack.oneRow ρ (β i) p

theorem play_harp (ρ : r.Row) (β : Button E → r.Cols) (f : Board u → u.K) :
    Rack.play (f ∘ harpNotes ρ β) = mat (harp ρ β) f :=
  play_render _ (tone_perfect u) (harp ρ β) _ (castShuttle ρ β) (fun _ => rfl)
    (hum_sum_bridge ρ β) f

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Loom
