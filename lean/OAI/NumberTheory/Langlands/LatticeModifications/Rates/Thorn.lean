module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Negative
public import OAI.NumberTheory.Langlands.EN.TensPi
public import OAI.NumberTheory.Langlands.EN.EntropyPull
public import OAI.NumberTheory.Langlands.Lab.Pack
public import OAI.NumberTheory.Langlands.EN.GeoBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tensoring tests with scratch registers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Thorn

open EN Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

/-- An ordinary probe (trivial scratch register). -/
def single (x : State G A) : Thorn G A :=
  ⟨K.unit,0,x ⊗ₑ 0⟩

@[simp] theorem energy_single (x y : State G A) :
    (single x).energy y = dist y x ^ 2 := by
  change dist (y ⊗ₑ (0 : State G K.unit)) (x ⊗ₑ 0) ^ 2 = _
  rw [dist_tens_tens_right]

@[simp] theorem pulse_single_self (o x : State G A) :
    (single o).pulse o x = 0 := by simp [pulse, dist_comm o x]

/-- Push along a label gate. -/
def along (e : Gate A B) (z : Thorn G A) : Thorn G B :=
  ⟨z.extra,z.base,push (e.prod (.refl _)) z.test⟩

@[simp] theorem energy_along (e : Gate A B) (z : Thorn G A) (x : State G A) :
    (z.along e).energy (push e x) = z.energy x := by
  unfold along energy
  simpa only [push_prod, push_refl] using
    congrArg (· ^ 2) (dist_push (e.prod (.refl _)) (x ⊗ₑ z.base) z.test)

@[simp] theorem pulse_along (e : Gate A B) (z : Thorn G A) (o x : State G A) :
    (z.along e).pulse (push e o) (push e x) = z.pulse o x := by simp [pulse]

/-- Pair of probes on two registers. -/
def prod (z : Thorn G A) (w : Thorn G B) : Thorn G (A.prod B) :=
  ⟨z.extra.prod w.extra, z.base ⊗ₑ w.base,
    push (.shuffle ..) (z.test ⊗ₑ w.test)⟩

@[simp] theorem energy_prod (z : Thorn G A) (w : Thorn G B)
    (x : State G A) (y : State G B) :
    (z.prod w).energy (x ⊗ₑ y) = z.energy x + w.energy y := by
  change dist ((x ⊗ₑ y) ⊗ₑ (z.base ⊗ₑ w.base))
    (push (.shuffle ..) (z.test ⊗ₑ w.test)) ^2 = _
  rw [← push_shuffle, dist_push, dist_tens_sq]
  rfl

@[simp] theorem pulse_prod (z : Thorn G A) (w : Thorn G B)
    (x x' : State G A) (y y' : State G B) :
    (z.prod w).pulse (x ⊗ₑ y) (x' ⊗ₑ y') = z.pulse x x' + w.pulse y y' := by
  simp only [pulse, energy_prod, dist_tens_sq]; ring

variable {ι : Type*} [Fintype ι] {C : ι → Lab K}

def pi (p : Parts B C) (z : ∀ i, Thorn G (C i)) : Thorn G B :=
  let q := Parts.pack (fun i ↦ (z i).extra)
  ⟨_,tensPi q fun i ↦ (z i).base,tensPi (p.prod q) fun i ↦ (z i).test⟩

@[simp] theorem energy_pi (p : Parts B C) (z : ∀ i, Thorn G (C i)) (x : ∀ i, State G (C i)) :
    (pi p z).energy (tensPi p x) = ∑ i, (z i).energy (x i) := by
  let q := Parts.pack (fun i ↦ (z i).extra)
  change dist (tensPi p x ⊗ₑ tensPi q (fun i ↦ (z i).base))
    (tensPi (p.prod q) (fun i ↦ (z i).test)) ^ 2 = _
  rw [← tensPi_prod, dist_tensPi]
  rfl

@[simp] theorem pulse_pi (p : Parts B C) (z : ∀ i, Thorn G (C i)) (o x : ∀ i, State G (C i)) :
    (pi p z).pulse (tensPi p o) (tensPi p x) = ∑ i, (z i).pulse (o i) (x i) := by
  simp only [pulse, dist_tensPi, energy_pi, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

variable {L : LabelKit} {H : Geo L} {F : KitFun K L}

/-- Realize after repetition. -/
def up (z : Thorn (H.pull F) A) : Thorn H (F A) :=
  ⟨F z.extra, repeated z.base, push (F.mul _ _).symm (repeated z.test)⟩

@[simp] theorem energy_up (z : Thorn (H.pull F) A) (x : State (H.pull F) A) :
    z.up.energy (repeated x) = z.energy x := by
  change dist (repeated x ⊗ₑ repeated z.base)
    (push (F.mul _ _).symm (repeated z.test)) ^ 2 = _
  rw [← dist_push (F.mul _ _), ← repeated_tens]
  simp [energy, -repeated_tens]

@[simp] theorem pulse_up (z : Thorn (H.pull F) A) (o x : State (H.pull F) A) :
    z.up.pulse (repeated o) (repeated x) = z.pulse o x := by simp [pulse]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Thorn
