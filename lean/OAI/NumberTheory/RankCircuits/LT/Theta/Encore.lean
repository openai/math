module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Dihedral
public import OAI.NumberTheory.RankCircuits.LT.Kernel.GroundFloor
public import OAI.NumberTheory.RankCircuits.LT.CFT.Seam
import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Dais
import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Coda
import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Chime

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open scoped Classical

open Theta

theorem Theta.dihedral [CFT.Post] [CFT.Global] [Kernel.GroundFloor] : Dihedral where
  occurs {K L} _ _ _ _ flight two tc χ cont fin prin nt res := by
    let t : Duet K L := ⟨flight,two⟩
    let b : t.Baton := ⟨tc,χ,cont,fin,prin,nt,res⟩
    obtain ⟨x,hx⟩ := Function.ne_iff.mp b.nonzero
    let z : Tones K := fun _ v => v.T.act b.theta x / b.theta x
    have f p (h : b.Clean p) (v : Spot K (some p)) (w : t.Over v) :
        z p v = if t.Split v then b.χ w.val.P + (b.χ w.val.P)⁻¹ else 0 := by
      unfold z
      rw [h.hears v w, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hx]
    refine ⟨{p | b.Clean p}, b.clean, z, ⟨b.theta, ?_, b.nonzero⟩, fun p hp v w e =>
      f p hp v ⟨w,e⟩⟩
    exact {
      continuous := b.continuous_theta
      bounded := b.bounded
      rational := b.rational
      center := fun _ _ => by rw [b.center]; simp
      knob := fun v => b.knob v
      sph := fun _ hp v => (show b.Clean _ from hp).sph v
      tone := fun p hp v => by
        change b.Clean _ at hp
        obtain ⟨w⟩ := t.over_nonempty v
        rw [f p hp v w]
        exact hp.hears v w
      cusp := b.cusp }

end OAI.NumberTheory.RankCircuits.LT
