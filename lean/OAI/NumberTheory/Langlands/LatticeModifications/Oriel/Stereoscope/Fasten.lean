module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Weld
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-! # Matching slots -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false


variable {σ : Type} [Fintype σ] {d : σ → ℕ}
variable (k : Stereoscope t U F a m d)

namespace Stereoscope

lemma slot_width (w i) :
    (k.slot w i).tag.width = (port U F m w (k.point i)).tag.width := by
  erw [slot, port,Playbill.plate_width,Playbill.plate_width]
  exact congrArg (_ + ·) (k.width i)

lemma slot_yaw (w i) : (k.slot w i).tag.yaw = 0 := by
  erw [slot,Playbill.plate_yaw]
  change 0 + (k.tag i).yaw = 0
  rw [zero_add, k.zero]

lemma flush [CastLaw] {n n' : ℕ} (ha : 0 < a)
    (o : (bare x U F m).Stocked n) (p : (t.bill U F a m).Stocked n') :
    k.Flush := by
  have pay (w i) (l : k.raw.live w i) :
      (t.bill U F a m).roll.live ((t.entrance U F a m).obj w) (k.point' i) := by
    change XP.Live F a (k.slot w i).tag.width (k.slot w i).tag.yaw
    rw [slot_width,slot_yaw]
    exact live_zero ha l
  exact ⟨o.cast,p.cast,k.slot_yaw,pay,
    fun w i l => (p.lit (pay w i l)).valuable (by exact le_rfl) p.basic.heading⟩

end Stereoscope
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
