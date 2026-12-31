module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.Bilateral
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import Mathlib.Tactic.Linarith

/-!
# Speed directions of station schedules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open FieldSetup
set_option autoImplicit false

namespace ClockData

variable {Leg : Type} {c : ClockData Leg}

lemma Strict.native_speed {u l} {p : ℕ} (h : c.Strict l u) (g : c.Spread (Real.log p) u)
    (hp : 0 < p) :
    c.Native p l (c.speed u) := by
  refine ⟨c.speed_pos _, h.pairwise.imp ?_, ?_⟩
  · intro i i' hb
    rw [speed, speed, len, len, ← Real.exp_neg, ← Real.exp_neg, Real.exp_lt_exp, neg_lt_neg_iff]
    exact hb _ _
  · intro i i'
    have hs :
        u (c.onset (.inl i)) - u (c.onset (.inl i')) < Real.log p := g i _ i' _
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    rw [speed, speed, len, len, ← Real.exp_neg, ← Real.exp_neg,
      ← Real.exp_log hp', ← Real.exp_add, Real.exp_lt_exp]
    linarith

end ClockData

namespace Station
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*}

def walk (r : Station I l y) (b : Badge) : S.clock.Osc → ℝ :=
  S.clock.spreadAxes (S.clock.speed (r.s0.color b.col))

variable {r : Station I l y} {U : UFrame I} {A : Badges} {k : ℕ} {b : Badge}


lemma Valid.native_speed (h : r.Valid U A) (hb : b ∈ A.atSlot k) :
    S.clock.Native p ((y k).order (r.s0.side b.col)) (S.clock.speed (r.s0.color b.col)) := by
  obtain ⟨h',rfl⟩ := Badges.mem_atSlot.mp hb
  exact (h.strict b h').1.native_speed (h.strict b h').2 p.property.pos

lemma Valid.walk (h : r.Valid U A) (hb : b ∈ A.atSlot k)
    {w} (hw : (y k).Accepts w (r.s0.side b.col)) :
    r.walk b ∈ (y k).cone w p :=
  hw.cone_subset (h.native_speed hb).spreadAxes

end Station
end OAI.NumberTheory.Langlands.LatticeModifications

