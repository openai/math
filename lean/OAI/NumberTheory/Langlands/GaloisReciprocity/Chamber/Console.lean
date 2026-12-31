module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Kick
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Blocks
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scale

/-!
# Resolution settings for the row and column signals

Words consist of `levels s` residue digits. The hidden Cartesian grid has
a subexponential buffer sized to avoid wrap-around for pressure kicks.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch Real

structure Modem (E : Type) [Field E] [NumberField E] where
  θ : Dial E
  k : ℕ
  digit : Nontrivial (θ.Word k)
  /-- Dimension of hidden grid. -/
  d : ℕ

variable {E : Type} [Field E] [NumberField E]

def levels (s : Scale) := s.m ^ 100 + 1
lemma levels_pos (s : Scale) : 0 < levels s := Nat.succ_pos _

namespace Modem

variable (m : Modem E) (s : Scale)

abbrev R := m.θ.Word m.k
def depth := m.k * levels s
abbrev Mark := m.θ.Word (m.depth s)
abbrev lift := m.θ.mark (m.depth s)
abbrev digitMap := m.θ.mark m.k

abbrev pack := Blocks.pack m.θ.v.Comp m.k (levels s) (levels_pos _)

lemma pack_lift (c : m.θ.Local) :
    (m.pack s).red (m.lift s c) = m.digitMap c := rfl

def vol : ℝ := Nat.card (m.Mark s)

lemma vol_card : m.vol s = (Nat.card m.R : ℝ) ^ levels s := by
  rw [←Nat.cast_pow]
  exact congrArg (fun n : ℕ => (n : ℝ)) (m.pack s).card

lemma digit_size : (1:ℝ) < Nat.card m.R := by
  let := m.digit
  exact_mod_cast Finite.one_lt_card

lemma vol_gt : 1 < m.vol s := by
  rw [m.vol_card]
  exact one_lt_pow₀ m.digit_size (levels_pos s).ne'

lemma vol_pos : 0 < m.vol s := zero_lt_one.trans (m.vol_gt s)

lemma log_vol : log (m.vol s) = levels s * log (Nat.card m.R) := by
  rw [vol_card, Real.log_pow]

def band : ℕ+ :=
  ⟨⌈m.vol s * exp (s.M ^ 90)⌉₊,
    Nat.ceil_pos.mpr (mul_pos (m.vol_pos s) (exp_pos _))⟩

lemma band_lo : m.vol s * exp (s.M ^ 90) ≤ m.band s := Nat.le_ceil _
lemma band_hi : (m.band s : ℝ) ≤ m.vol s * exp (s.M ^ 90) + 1 :=
  (Nat.ceil_lt_add_one (mul_pos (m.vol_pos s) (exp_pos _)).le).le

abbrev Hidden := Grid m.d (m.band s)
abbrev Console := Kick m.θ m.d (m.depth s) (m.band s)

structure Valid (k : m.Console s) : Prop where
  wave : k.W = exp (s.M ^ 88)
  cost :
    k.Sound s.M
      (m.vol s * exp (s.M ^ 87))
      (exp (-(s.M ^ 86)))
      (exp (-(s.M ^ 84)))
      (exp (-(s.M ^ 85)))

variable {I : Type} {U : UFrame I}

/-- Console sequence; Kick costs are purely scalar. -/
abbrev Fleet (m : Modem E) (s : Frame U) := ∀ i, m.Console (s i)

def Works {s : Frame U} (k : Fleet m s) : Prop :=
  ∀ᶠ i in U.f, m.Valid (s i) (k i)

lemma console_nonempty : Nonempty (m.Console s) := ⟨⟨0, fun _ => 0, fun _ _ => 0⟩⟩

end Modem

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
