module

public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.PosReal
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Rescaling length on a lattice

Use `Weight c L` for the lattice measured in units of size `1/c`.
The change of units is explicit; use `Weight.mk`, `Weight.val` for conversions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A lattice with rank multiplied by a positive real number. -/
@[ext] structure Weight (c : PosReal) (L : Type*) where
  val : L

namespace Weight

variable {c : PosReal} {L : Type*}

theorem val_injective : Function.Injective (val : Weight c L → _) :=
  fun _ _ => Weight.ext

instance [Lattice L] : Lattice (Weight c L) :=
  letI : LE (Weight c L) := ⟨fun x y => x.val ≤ y.val⟩
  letI : LT (Weight c L) := ⟨fun x y => x.val < y.val⟩
  letI : Max (Weight c L) := ⟨fun x y => ⟨x.val ⊔ y.val⟩⟩
  letI : Min (Weight c L) := ⟨fun x y => ⟨x.val ⊓ y.val⟩⟩
  val_injective.lattice val Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

section Lattice
variable [Lattice L]

/-- The change of units doesn't change the order. -/
def valOrderIso : Weight c L ≃o L where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem val_le {x y : Weight c L} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl
@[simp] theorem val_lt {x y : Weight c L} : x.val < y.val ↔ x < y := Iff.rfl
@[simp] theorem val_sup (x y : Weight c L) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] theorem val_inf (x y : Weight c L) : (x ⊓ y).val = x.val ⊓ y.val := rfl

instance [BoundedOrder L] : BoundedOrder (Weight c L) where
  top := ⟨⊤⟩
  bot := ⟨⊥⟩
  le_top x := val_le.mp (show x.val ≤ ⊤ from le_top)
  bot_le x := val_le.mp (show ⊥ ≤ x.val from bot_le)

@[simp] theorem val_top [BoundedOrder L] : (⊤ : Weight c L).val = ⊤ := rfl
@[simp] theorem val_bot [BoundedOrder L] : (⊥ : Weight c L).val = ⊥ := rfl
end Lattice

instance [CompleteLattice L] : CompleteLattice (Weight c L) :=
  letI : SupSet (Weight c L) := ⟨fun s => ⟨⨆ x ∈ s, x.val⟩⟩
  letI : InfSet (Weight c L) := ⟨fun s => ⟨⨅ x ∈ s, x.val⟩⟩
  val_injective.completeLattice val val_le val_lt val_sup val_inf
    (fun _ => rfl) (fun _ => rfl) val_top val_bot

section Ranked
variable [Lattice L] [Ranked L]

instance : Ranked (Weight c L) where
  rk x := c * rk x.val
  rk_strictMono _ _ h :=
    mul_lt_mul_of_pos_left (rk_strictMono (val_lt.mpr h)) c.property
  rk_sup_add_rk_inf x y := by
    rw [← mul_add, ← mul_add, val_sup, val_inf, rk_sup_add_rk_inf]

@[simp] theorem rk_def (x : Weight c L) : rk x = c * rk x.val := rfl

@[simp] theorem gap_eq_mul (x y : Weight c L) : gap x y = c * gap x.val y.val := by
  rw [gap, gap, rk_def, rk_def, val_inf, mul_sub]

@[simp] theorem rdist_eq_mul (x y : Weight c L) : rdist x y = c * rdist x.val y.val := by
  rw [rdist, rdist, gap_eq_mul, gap_eq_mul, mul_add]

instance [RankCC L] : RankCC (Weight c L) where
  complete x y := by
    let := Ranked.metricSpace (Weight c L)
    let := Ranked.metricSpace L
    have hc : 0 < (c : ℝ) := c.property
    have hf : LipschitzWith ⟨(c : ℝ)⁻¹, inv_nonneg.mpr hc.le⟩
        (val : Weight c L → L) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      rw [dist_eq_rdist, dist_eq_rdist a b, rdist_eq_mul]
      exact le_of_eq (inv_mul_cancel_left₀ hc.ne' _).symm
    have hg : AntilipschitzWith ⟨c, hc.le⟩ (val : Weight c L → L) :=
      AntilipschitzWith.of_le_mul_dist fun a b => (rdist_eq_mul a b).le
    have hu := hg.isUniformInducing hf.uniformContinuous
    apply hu.isComplete_iff.mp
    rw [show (val : Weight c L → L) = valOrderIso from rfl, OrderIso.image_Icc]
    exact RankCC.complete _ _

end Ranked

instance [CompleteLattice L] [Ranked L] [CutOK L] : CutOK (Weight c L) where
  rk_bot := by rw [rk_def, val_bot, CutOK.rk_bot, mul_zero]

end Weight

end OAI.NumberTheory.Langlands
