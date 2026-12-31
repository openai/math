module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Input
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist

/-! Formula for an auxiliary plate after recutting at the fixed shutter. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Scope Matrix MGL Coil Digit
local notation "sc" => GeneralLinearGroup.scalar
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {i : S.clock.Aux} {d : S.Dial}

namespace Dial

structure Plays (p : Nat.Primes) (d : S.Dial) (i : S.clock.Aux) : Prop where
  fst : shutter ≤ d.a₁ i
  early : d.a₁ i ≤ d.extra (.inr i)
  late : d.extra (.inr i) ≤ d.a₂ i
  snd : d.a₂ i ≤ shutter + logP p

/-- Scalar power of β before applying the active frame. -/
def volume (d : S.Dial) (i : S.clock.Aux) (v : ℝ) : ℕ :=
  (if v ≤ d.a₂ i then 1 else 0) +
    if v ≤ d.extra (.inr i) then d.power (.inr i) else 0

namespace Plays

variable {k : ℤ} {u v : ℝ}

private lemma cycle {r : ℝ}
    (ek : after p shutter u = k) (ev : v = u + k * logP p)
    (hr : shutter ≤ r) (hr' : r ≤ shutter + logP p) :
    after p r u = if v ≤ r then k + 1 else k := by
  rw [after_eq] at ek ⊢
  rcases ek with ⟨_,_⟩
  split <;> push_cast <;> constructor <;> linarith

private lemma unit {r : ℝ}
    (ek : after p shutter u = k) (ev : v = u + k * logP p)
    (hr : shutter ≤ r) (hr' : r ≤ shutter + logP p) :
    Coil.single (beta p).z r u = if v ≤ r then ft p k (beta p).z else 1 := by
  unfold Coil.single
  rw [cycle ek ev hr hr', ek]
  split
  · rw [load_add_one (normal_tag _), mul_div_cancel_left]
  · rw [div_self']

theorem play (h : Plays p d i) {a : S.QuakeShape} {s : Bool} (X : l.Plate a s)
    (β : X.z (.inr i) = (beta p).z)
    (ek : after p shutter u = k) (ev : v = u + k * logP p) :
    X.auxM d i u = twist p k
      (sc _ ((beta p).z ^ d.volume i v) *
        if v ∈ Set.Ioc (d.a₁ i) (d.a₂ i) then contragredient (X.aux i) else 1) := by
  have e := h.early.trans h.late
  rw [Plate.auxM, map_mul, twist_scalar]
  congr 1
  · congr 1
    rw [Coil.aux, Coil.extra, β, unit ek ev (h.fst.trans e) h.snd,
      unit ek ev (h.fst.trans h.early) (h.late.trans h.snd),
      volume, map_pow, pow_add]
    split_ifs <;> simp
  · rw [Plate.auxAt, Cursor.aux, cycle ek ev h.fst (e.trans h.snd),
      cycle ek ev (h.fst.trans e) h.snd]
    by_cases h₁ : v ≤ d.a₁ i
    · simp [h₁, h₁.trans e, Set.mem_Ioc, not_lt.mpr h₁]
    by_cases h₂ : v ≤ d.a₂ i
    · simp [h₁, h₂, not_le.mp h₁, Set.mem_Ioc]
    simp [h₁, h₂, Set.mem_Ioc]

end Plays
end Dial
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
