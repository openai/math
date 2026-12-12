module

public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Pairing
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.FiniteProduct

/-!
# Maxwell test on the lower half of a register

The test controls unitary shear displacements on arbitrary numbers of
copies, relative to the square root of the number of copies. The upper
anchor extends a state from the lower half to the full register.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Circuit StateSpace Growth Filter
open scoped Matrix

namespace Microstates

variable (d : Microstates) {n : ℕ}

/-- Low-band state extends by hot digits. -/
def addTop (a : d.A (Line n)) : d.A (Board n Unit) :=
  d.splice rfl (run (ComplexDigits.unit _).toEquiv.symm a) (d.hot _)

/-- Shear test at finite level. -/
def Tests (a : d.A (Line n)) (B : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (g : Matrix J J ℂ), InversePair g gᴴ →
    let x : d.A (ComplexDigits n J) := packPi fun _ => a
    displacement (ComplexDigits.round g) x x ≤ B * √(Nat.card J)

end Microstates

namespace DigitScale

variable {ι : Type} (M : DigitScale ι)

def addHot (a : StateFamily M.toScaledFamily fun i => Line (M.N i)) :
    StateFamily M.toScaledFamily (fun i => ComplexDigits (M.width i) Unit) :=
  fun i => (M.microstates i).addTop (a i)

/-- Test on every copy-count/unitary sequence. -/
def Tested (a : StateFamily M.toScaledFamily fun i => Line (M.N i)) : Prop :=
  ∀ (J : ι → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (g : ∀ i, Matrix (J i) (J i) ℂ), (∀ i, InversePair (g i) (g i)ᴴ) →
    M.eval (fun i =>
      let x : M.arena i (ComplexDigits (M.N i) (J i)) := packPi fun _ => a i
      displacement (ComplexDigits.round (g i)) x x ^ 2 / Fintype.card (J i)) = 0

private structure StirTest where
  J : Type
  [finite : Fintype J]
  [dec : DecidableEq J]
  g : Matrix J J ℂ
  unitary : InversePair g gᴴ

attribute [local instance] StirTest.finite StirTest.dec

theorem Tested.uniform {M : DigitScale ι} {a} (h : M.Tested a) :
    ∃ b, M.toScale.Negligible b ∧ ∀ᶠ i in M.U, (M.microstates i).Tests (a i) (b i) := by
  have : Nonempty StirTest :=
    ⟨⟨Unit, 1, by rw [Matrix.conjTranspose_one]; exact .one⟩⟩
  let F (i : ι) (t : StirTest) : ℝ :=
    let x : M.arena i (ComplexDigits (M.N i) t.J) := packPi fun _ => a i
    displacement (ComplexDigits.round t.g) x x / √(Nat.card t.J)
  have hm (t : ι → StirTest) : M.toScale.Negligible fun i => F i (t i) := by
    unfold Scale.Negligible
    simp only [F, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.card_eq_fintype_card]
    exact h (fun i => (t i).J) (fun i => (t i).g) (fun i => (t i).unitary)
  obtain ⟨b, hb, he⟩ := Scale.negligible_uniform (.of_forall M.weight_pos) F hm
  refine ⟨b, hb, ?_⟩
  filter_upwards [he] with i hi
  intro J _ _ g hg x
  cases isEmpty_or_nonempty J
  · rw [Nat.card_of_isEmpty, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact (dist_eq_zero.mpr (Subsingleton.elim ..)).le
  · rw [← div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))]
    exact (le_abs_self _).trans (hi ⟨J, g, hg⟩)

end DigitScale

namespace Microstates

variable (d : Microstates) {n : ℕ}

theorem Tests.nonneg {d : Microstates} {a : d.A (Line n)} {B : ℝ} (h : d.Tests a B) : 0 ≤ B := by
  have he := h Unit 1 (by rw [Matrix.conjTranspose_one]; exact .one)
  dsimp only at he
  rw [Nat.card_unique, Nat.cast_one, Real.sqrt_one, mul_one] at he
  exact dist_nonneg.trans he

private theorem cold_disp {J : Type} [Fintype J] (g : Matrix J J ℂ) :
    let x : d.A (ComplexDigits n J) := packPi fun _ => d.cold (Line n)
    displacement (ComplexDigits.round g) x x = 0 := by
  simp only [cold, displacement, ← anchor_pi, ← anchor_prod, run_anchor, dist_self]

theorem tests_cold : d.Tests (d.cold (Line n)) 0 := by
  intro J _ _ g _ x
  rw [zero_mul]
  exact (d.cold_disp _).le

end Microstates

theorem DigitScale.tested_cold {ι : Type} (M : DigitScale ι) :
    M.Tested fun i => (M.microstates i).cold _ := by
  intro J _ _ g _
  refine Eq.trans ?_ M.eval_zero
  apply congrArg
  funext i
  dsimp
  have h := (M.microstates i).cold_disp (n := M.N i) (g i)
  dsimp only at h
  erw [h]
  simp

end OAI.NumberTheory.Transcendence.Schanuel
