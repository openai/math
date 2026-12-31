module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Sigil
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Stereoscope.Fasten
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-! # Assessing both fees -/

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


structure Bino (w : (x.scene U F m).seed.Obj) (y : ℚ) (p : knot t U F a m) : Prop where
  free : ValidBadge t U F a m ((t.entrance U F a m).obj w) p
  paid : ValidBadge t U F a m (atYaw t U F a m w y) p
  zero : (badge t U F a m ((t.entrance U F a m).obj w) p).tag.yaw = 0
  yaw : (badge t U F a m (atYaw t U F a m w y) p).tag.yaw = y

variable [CastLaw] {n : ℕ} (b : (t.bill U F a m).Stocked n)
  (w : (x.scene U F m).seed.Obj) (p : knot t U F a m)

abbrev purchase := badge t U F a m ((t.entrance U F a m).obj w) p

include b

lemma validBadge (free : p.val.tag.yaw = 0) {y}
    (live : XP.Live F a (purchase w p).tag.width y) :
    ValidBadge t U F a m (atYaw t U F a m w y) p ∧
    (badge t U F a m (atYaw t U F a m w y) p).tag.yaw = y := by
  have yaw : (badge t U F a m (atYaw t U F a m w y) p).tag.yaw = y := by
    rw [badge,Playbill.plate_yaw,free,add_zero]
  refine ⟨(b.lit ?_).valuable (by exact le_rfl) b.basic.heading,yaw⟩
  change XP.Live F a (purchase w p).tag.width (badge t U F a m (atYaw t U F a m w y) p).tag.yaw
  rw [yaw]
  exact live

lemma bino (free : p.val.tag.yaw = 0) {y}
    (live : XP.Live F a (purchase w p).tag.width y) :
    Bino w y p :=
  let h := validBadge b w p free live
  let k := validBadge b w p free (y := 0) ⟨live.white,le_rfl,live.nonneg.trans live.le⟩
  ⟨k.1,h.1,k.2,h.2⟩


variable {σ : Type} [Fintype σ] {d : σ → ℕ}

lemma Stereoscope.bino_at (k : Stereoscope t U F a m d) (i) {y}
    (live : XP.Live F a (port U F m w (k.point i)).tag.width y) :
    Bino w y (k.point' i) := by
  apply bino b _ _ (k.zero i)
  change XP.Live _ _ (k.slot w i).tag.width y
  rw [slot_width]
  exact live

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
