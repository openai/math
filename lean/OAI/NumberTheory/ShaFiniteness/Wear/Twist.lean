module
public import OAI.NumberTheory.ShaFiniteness.Wear.Deck

/-!
# Applying spin
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Shield Pas Classical
variable (u : Play) (g : Gauge u.d)

set_option backward.isDefEq.respectTransparency false in
theorem pal_twist :
    u.sendB (g.G 0) =
      u.z.spin (u.palRot g) u.palLabel (u.palK g) * u.z.vert (u.z.front (u.palE g)) := by
  apply u.br_ext; intro σ
  rw [u.sendB_apply, u.send_pure (g.Gpure 0 σ), Gauge.G]
  unfold Gauge.Gmat palRot palLabel palK palIndex palE pal
  standardize
  simp only [Pi.mul_apply]
  rw [Wear.twist,Port.infM_subport]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Port.infM,Port.vary,Port.Fiber,Port.snd]
  split_ifs <;> simp

end OAI.NumberTheory.ShaFiniteness.Init.Play
