module

public import OAI.NumberTheory.Langlands.TimeMode.ModeCost
public import OAI.NumberTheory.Langlands.ModeIrred
public import OAI.NumberTheory.Langlands.UOpsDual
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Duality on modes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.TimeMode

open Analysis.Langlands

open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] (p : TimeMode G)

/-- Contragredient mode. -/
def dual : TimeMode G := (p.1.dual, -p.2)

@[simp] theorem dual_fst : p.dual.1 = p.1.dual := rfl

@[simp] theorem dual_snd : p.dual.2 = -p.2 := rfl

@[simp] theorem dual_dual : p.dual.dual = p :=
  TimeMode.ext p.1.dual_dual (neg_neg _)

theorem dual_injective : Function.Injective (dual (G := G)) :=
  (show Function.Involutive (dual (G := G)) from dual_dual).injective

@[simp] theorem dual_inj (q) : p.dual = q.dual ↔ p = q := dual_injective.eq_iff

theorem dual_eq_iff (q) : p.dual = q ↔ p = q.dual := by rw [← dual_inj p, dual_dual]

theorem dim_dual : p.dual.dim = p.dim := p.1.dim_dual

theorem char_dual (z) : p.dual.char z = p.char z⁻¹ := by
  rw [char_apply, char_apply, Prod.fst_inv, Prod.snd_inv, dual_fst, dual_snd,
    timeChar_inv, UDual.char_dual]

theorem conj_char (z) : conj (p.char z) = p.dual.char z :=
  (p.urep.char_inv z).symm.trans (p.char_dual z).symm

theorem irred_dual : p.dual.irred = p.irred.dual :=
  UDual.char_injective (funext fun z => by
    rw [irred_char, char_dual, UDual.char_dual, irred_char])

theorem char_injective : Function.Injective (char (G := G)) := by
  intro x y h
  exact irred_injective (UDual.char_injective (by simpa only [irred_char]))

theorem selfDual_iff : p.SelfDual ↔ p.dual = p := by
  constructor
  · intro h
    refine char_injective (funext fun z => ?_)
    rw [← conj_char]
    apply Complex.ext <;> simp [h z]
  · intro h z
    have t := congrArg Complex.im (p.conj_char z)
    rw [Complex.conj_im, h] at t
    linarith

@[simp] theorem selfDual_dual : p.dual.SelfDual ↔ p.SelfDual := by
  rw [selfDual_iff, selfDual_iff, dual_dual, eq_comm]

@[simp] theorem orbitCard_dual : p.dual.orbitCard = p.orbitCard := by
  classical
  unfold orbitCard
  exact if_congr p.selfDual_dual rfl rfl

theorem SelfDual.snd_eq_zero {p : TimeMode G} (h : p.SelfDual) : p.2 = 0 := by
  have t : -p.2 = p.2 := congrArg Prod.snd ((selfDual_iff p).mp h)
  linarith

variable (G)

/-- Trivial mode. -/
def triv : TimeMode G := (1, 0)

@[simp] theorem triv_fst : (triv G).1 = 1 := rfl

@[simp] theorem triv_snd : (triv G).2 = 0 := rfl

@[simp] theorem dual_triv : (triv G).dual = triv G :=
  TimeMode.ext UDual.dual_one (neg_zero)

theorem dim_triv : (triv G).dim = 1 := UDual.dim_one

theorem char_triv : (triv G).char = 1 := by
  ext z : 1
  simp [char_apply]

theorem irred_triv : (triv G).irred = 1 :=
  UDual.char_injective (by rw [irred_char, char_triv, UDual.char_one])

theorem ρ_triv (z) : (triv G).ρ z = 1 := by
  rw [ρ_apply]
  change timeChar (-0) z.1 • (1 : UDual G).ρ z.2 = _
  simp
  rfl

end OAI.NumberTheory.Langlands.TimeMode
