module

public import OAI.NumberTheory.Transcendence.Groups.RSys.MatchDefs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
import OAI.NumberTheory.Transcendence.Groups.RSys.Transport
import OAI.NumberTheory.Transcendence.Groups.Group.Basic

/-!
# Comparison tests for transport

The test system keeps the source comparison matrix and records the source
and target Hodge actions, the twists of the comparison, and the étale
comparison matrices. Knowing the groups of the forward and reverse
test systems gives the full transport law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonTest

open Groups Matrix RSys

inductive Slot (E : Type)
  | source : HT → Slot E
  | target : HT → Slot E
  | twisted : GalC → Slot E
  | reading : E → Slot E

variable {n m E : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (σ : GalC)
variable (X Y : RSys ⊤ HT n) (c : E → GL n ℂ) (X' Y' : RSys ⊤ HT m) (c' : E → GL m ℂ)

/-- Test system on the source space, retaining the source periods. -/
def system : RSys ⊤ (Slot E) n where
  P := X.P
  T g :=
    let B := X.bridge Y σ
    match g with
    | .source h => X.T h
    | .target h => B⁻¹ * Y.T h * B
    | .twisted τ => B⁻¹ * twist τ B
    | .reading e => B⁻¹ * c e

lemma mt_source_system : (system σ X Y c).mt Slot.source = X.group := rfl

lemma system_unit :
    system (E := E) σ (unit ..) (unit ..) 1 = unit .. := by
  refine RSys.ext rfl (funext fun i => ?_)
  cases i <;> simp [system]

lemma system_sum :
    system σ (X.sum X') (Y.sum Y') (fun e => glSum (c e, c' e)) =
      (system σ X Y c).sum (system σ X' Y' c') := by
  refine RSys.ext rfl (funext fun i => ?_)
  cases i <;>
    simp only [system, sum_T, sum_bridge, twist_glSum, ← map_inv, ← map_mul] <;> rfl

lemma system_tens :
    system σ (X.tens X') (Y.tens Y') (fun e => glTens (c e, c' e)) =
      (system σ X Y c).tens (system σ X' Y' c') := by
  refine RSys.ext rfl (funext fun i => ?_)
  cases i <;>
    simp only [system, tens_T, tens_bridge, twist_glTens, ← map_inv, ← map_mul] <;> rfl

lemma system_dual :
    system σ X.dual Y.dual (fun e => glDual (c e)) = (system σ X Y c).dual := by
  refine RSys.ext rfl (funext fun i => ?_)
  cases i <;>
    simp only [system, dual_T, dual_bridge, twist_glDual, map_mul, map_inv]

variable {σ X Y c X' Y' c'}

lemma system_isHom {f g} (h : MatchedHom σ X Y c X' Y' c' f g) :
    (system σ X Y c).IsHom (system σ X' Y' c') f := by
  refine ⟨h.fst.rat, h.fst.rat_dR, ?_⟩
  have hw := h.bridge_comm
  intro i
  cases i with
  | source i => exact h.fst.comm i
  | target i => exact msq_mul (msq_mul (msq_inv hw) (h.snd.comm i)) hw
  | twisted τ =>
    have hc := congrArg (twist τ) hw
    rw [twist_matrix_mul, twist_matrix_mul, h.fst.rat τ (.rat τ), h.snd.rat τ (.rat τ)] at hc
    exact msq_mul (msq_inv hw) hc
  | reading e => exact msq_mul (msq_inv hw) (h.comm e).symm

lemma group_system_eq (h : Transport σ X Y c X.group Y.group) :
    (system σ X Y c).group = X.group := by
  refine le_antisymm ?_ ((system σ X Y c).mt_le_group Slot.source)
  apply group_top_le _ X.zClosed_group X.definedOver_group
  intro i
  cases i with
  | source t => exact X.T_mem_group t
  | target t => exact (h.inv_conj _).mpr (Y.T_mem_group t)
  | twisted τ => exact h.twists τ
  | reading e => exact h.coset e

lemma conj_mem_of_group_system_eq (h : (system σ X Y c).group = X.group)
    {g} (hg : g ∈ Y.group) : (X.bridge Y σ)⁻¹ * g * X.bridge Y σ ∈ X.group := by
  let B := X.bridge Y σ
  let f := (MulAut.conj B⁻¹).toMonoidHom
  let N := X.group.comap f
  have mem (g) : g ∈ N ↔ B⁻¹ * g * B ∈ X.group := by
    change (B⁻¹ * g * (B⁻¹)⁻¹ ∈ X.group) ↔ _
    rw [inv_inv]
  have : DefinedOver ℚ (N : Set (GL n ℂ)) := by
    intro τ hτ g hg
    have he := X.definedOver_group τ hτ ((mem g).mp hg)
    rw [twist_mul, twist_mul, twist_inv] at he
    have ht : B⁻¹ * twist τ B ∈ X.group :=
      h.le ((system σ X Y c).T_mem_group (.twisted τ))
    apply (mem _).mpr
    convert X.group.mul_mem (X.group.mul_mem ht he) (X.group.inv_mem ht) using 1
    group
  exact (mem g).mp (Y.group_top_le
    (X.zClosed_group.comap
      ((regular_mulAut_conj B⁻¹).mulEquiv_toMonoidHom))
    this
    (fun t => (mem _).mpr <| h.le ((system σ X Y c).T_mem_group (.target t)))
    hg)

/-- Testing criterion. The system prove a forward inclusion
and, in a reversible class, both inclusions. -/
theorem transport_of_group_system_eq {d : E → GL n ℂ}
    (h : (system σ X Y c).group = X.group)
    (h' : (system σ⁻¹ Y X d).group = Y.group) :
    Transport σ X Y c X.group Y.group where
  conj g := by
    constructor
    · intro hg
      simpa only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
        using conj_mem_of_group_system_eq h hg
    · intro hg
      have ha := conj_mem_of_group_system_eq h' (X.definedOver_group σ⁻¹ (.rat _) hg)
      rw [bridge_inv, twist_inv, inv_inv, ← twist_inv, ← twist_mul, ← twist_mul] at ha
      have hb := Y.definedOver_group σ (.rat _) ha
      rw [show σ⁻¹ = σ.symm from rfl, twist_twist_symm] at hb
      exact hb
  twists τ := h.le ((system σ X Y c).T_mem_group (.twisted τ))
  coset e := h.le ((system σ X Y c).T_mem_group (.reading e))

end OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonTest
