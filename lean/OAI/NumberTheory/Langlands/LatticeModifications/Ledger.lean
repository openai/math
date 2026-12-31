module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab

/-!
# Ledger geometry

Coordinate system for a tester: width coordinates on an active supply face,
plus optional rational credit/debit coordinates. The live positions at which we
want actual positive probes include the open price cone and may also include faces.

Used in Papers 4–5 for vertical costs and variants.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab Supply

/-- Coordinate system, cones for pricing and positive evaluation. -/
structure Ledger (F : Face) (D ι : Type) [AddCommGroup D] [Module ℚ D] where
  chart : ((F → ℚ) × D) ≃ₗ[ℚ] (ι → ℚ)
  eff : D → Prop
  cone : Lab ι
  live : (Col → ℚ) → D → Prop

namespace Ledger

variable {F : Face} {D ι : Type} [AddCommGroup D] [Module ℚ D]
    (L : Ledger F D ι)

def label (x : Col → ℚ) (d : D) : ι → ℚ := L.chart (F.pack x, d)

@[simp] theorem label_zero : L.label 0 0 = 0 := by
  rw [label, map_zero]
  exact map_zero L.chart

theorem label_add (x d y e) : L.label (x + y) (d + e) = L.label x d + L.label y e :=
  map_add L.chart (F.pack x, d) (F.pack y, e)

theorem label_neg (x d) : L.label (-x) (-d) = -L.label x d :=
  map_neg L.chart (F.pack x, d)

theorem label_sub (x d y e) : L.label (x - y) (d - e) = L.label x d - L.label y e := by
  simp only [sub_eq_add_neg, label_add, label_neg]

theorem label_smul (a : ℚ) (x d) : L.label (a • x) (a • d) = a • L.label x d :=
  map_smul L.chart a (F.pack x, d)

theorem label_nsmul (n : ℕ) (x d) : L.label (n • x) (n • d) = n • L.label x d :=
  map_nsmul L.chart n (F.pack x, d)

def width : (ι → ℚ) →ₗ[ℚ] (Col → ℚ) :=
  F.extend.comp ((LinearMap.fst ..).comp L.chart.symm.toLinearMap)

def yaw : (ι → ℚ) →ₗ[ℚ] D := (LinearMap.snd ..).comp L.chart.symm.toLinearMap

theorem supports_width (z) : F.supports (L.width z) :=
  F.supports_extend _

theorem width_label {x} (hx : F.supports x) (d) : L.width (L.label x d) = x := by
  change F.extend (L.chart.symm (L.label x d)).1 = _
  rw [label, LinearEquiv.symm_apply_apply]
  exact hx.extend_pack

@[simp] theorem yaw_label (x d) : L.yaw (L.label x d) = d :=
  congrArg Prod.snd (L.chart.symm_apply_apply _)

@[simp] theorem label_self (z) : L.label (L.width z) (L.yaw z) = z := by
  change L.chart (F.pack (F.extend _), _) = _
  rw [Face.pack_extend]
  exact L.chart.apply_symm_apply _

/-- Ledger axioms:
* effective yaw and live cones;
* live means the total coordinates give a (closed extended) price label,
  width positive somewhere per slot, effective yaw;
* interior price labels are all live.
-/
structure Valid : Prop where
  eff_zero : L.eff 0
  eff_add {d e} : L.eff d → L.eff e → L.eff (d + e)
  eff_smul {a : ℚ} {d} : 0 ≤ a → L.eff d → L.eff (a • d)
  live_add {x d y e} : L.live x d → L.live y e → L.live (x + y) (d + e)
  live_smul {a : ℚ} {x d} : 0 < a → L.live x d → L.live (a • x) (a • d)
  live_supports {x d} : L.live x d → F.supports x
  live_nonneg {x d} : L.live x d → 0 ≤ x
  live_positive {x d} : L.live x d → ∀ r ∈ F.slots, ∃ k, 0 < x (r,k)
  live_eff {x d} : L.live x d → L.eff d
  live_nn {x d} : L.live x d → L.cone.NN (qr (L.label x d))
  live_of_pos {x d} :
    F.supports x → L.cone.Pos (qr (L.label x d)) → L.live x d

/-- Live predicate as a function of the price label. -/
def openAt (z) := L.live (L.width z) (L.yaw z)

namespace Valid

variable {L} (h : L.Valid)
include h

theorem openAt_of_live {x d} (a : L.live x d) : L.openAt (L.label x d) := by
  rwa [openAt, width_label _ (h.live_supports a), yaw_label]

theorem openAt_of_pos {z} (a : L.cone.Pos (qr z)) : L.openAt z :=
  h.live_of_pos (L.supports_width _) (by rwa [label_self])

theorem nn_of_openAt {z} (a : L.openAt z) : L.cone.NN (qr z) := by
  simpa only [label_self] using h.live_nn a

theorem openAt_add {y z} (a : L.openAt y) (b : L.openAt z) : L.openAt (y + z) := by
  rw [openAt, map_add, map_add]
  exact h.live_add a b

theorem openAt_smul {p : ℚ} {z} (hp : 0 < p) (a : L.openAt z) : L.openAt (p • z) := by
  rw [openAt, map_smul, map_smul]
  exact h.live_smul hp a

end Valid

end Ledger
end OAI.NumberTheory.Langlands.LatticeModifications
