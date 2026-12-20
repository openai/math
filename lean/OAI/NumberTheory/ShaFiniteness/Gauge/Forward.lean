module
public import OAI.NumberTheory.ShaFiniteness.Gauge.ReadGain
public import OAI.NumberTheory.ShaFiniteness.Gauge.Crop

/-!
# Gauge estimate via padding
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Square
open Filter OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open Gauge
variable {D : Script} (S : Square D)

theorem gauge_forward (h : S.LeakLaw) (room : Room D.S D.n) (g : Gauge D) (r : g.Ramp)
    (hs : r.slot ∈ S.menu) (hr : r.Eligible) : S.Forward r g.ok hs := by
  classical
  obtain ⟨p⟩ := g.pad room
  unfold Forward
  intro s
  have e (j E) (hE : E ∈ (r.probe g.ok).extra) : Commute (D.lift (p.proj j)) E := by
    obtain ⟨k,-,rfl⟩ := Finset.mem_image.mp hE
    exact p.proj_extra j k
  rw [S.gain_probe s p.block _ (fun j => p.proj_G j 0) e,
    S.gain_web s p.block]
  apply Finset.sum_le_sum
  intro j _
  have a := h s (p.big j) _ _ (p.slides j r hr)
  rw [Pad.lo,Pad.hi,p.curtain,p.curtain] at a
  exact le_trans (S.gain_read s p j r _) a

end OAI.NumberTheory.ShaFiniteness.Square
