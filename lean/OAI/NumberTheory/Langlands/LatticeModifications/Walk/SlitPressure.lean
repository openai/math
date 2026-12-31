module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Pressure forcing from a slit -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk
open Node Heat

section
variable {L : Type*} [PartialOrder L] [BoundedOrder L] (F : State L)

lemma State.tr_add (α β : L → ℝ) :
    F.tr (fun x => α x + β x) = F.tr α + F.tr β := by
  unfold tr
  rw [← finsum_add_distrib (F.finite_sub ..) (F.finite_sub ..)]
  exact finsum_congr fun _ => by ring

lemma State.tr_smul (α : L → ℝ) (c : ℝ) :
    F.tr (fun x => c * α x) = c * F.tr α := by
  unfold tr
  rw [mul_finsum]
  exact finsum_congr fun _ => by ring

lemma State.tr_harmonic (α : Node → L → ℝ) (h : ∀ x, Harmonic (fun w => α w x)) :
    Harmonic (fun w => F.tr (α w)) := by
  intro w
  unfold step
  rw [← tr_smul, ← tr_smul, ← tr_add]
  exact congrArg F.tr (funext fun x => h x w)
end

namespace SlitAt

open Combinatorics.Langlands

variable {L : Type*} [Lattice L] [BoundedOrder L]
  (S : L ≃o L) (ρ : RankFn L) (F : State L) {h : ℕ} (t : ℕ) (U : L) {a : ℤ}

private def restricted (w : Node) :=
  F.tr fun x => ρ ((ord S).run w (x ⊓ U))

local notation "z" => restricted S ρ F U
local notation "G" => (fun w => run (states (ord S)) w F)
local notation "v" => (fun w => State.tr (G w) (boundary S ρ))

private def debt (w : Node) : ℝ :=
  ⨆ u, -((G w).d1 (G u) ρ + t * v u)

local notation "d" => debt S ρ F t

private lemma restored_gap (w) (hw : (ord S).run w U = ⊤) :
    (restored S F U w hw).d1 (G w) ρ = (G w).tr ρ - z w := by
  have le : restored S F U w hw ≤ G w := by
    intro i
    dsimp only
    rw [states_run_apply]
    exact (ord S).run_mono w inf_le_left
  rw [State.d1_of_le _ le]
  congr 1
  unfold restricted State.tr
  refine finsum_congr fun i => ?_
  refine congrArg (ρ ((restored S F U w hw) i) - ρ ·) ?_
  rw [State.ref_apply]
  split <;> simp [hw]

variable {S ρ F t U} (s : SlitAt S ρ F h t U a)
  (hp : ∀ x, ρ (S x) = ρ x)

include s in
private lemma restricted_root (hb : ρ ⊥ = 0) :
    F.tr ρ - a * ρ ⊤ ≤ 2 * z root := by
  have e := F.tr_shift ρ (-a)
  rw [Int.cast_neg, hb, sub_zero, neg_mul, ← sub_eq_add_neg] at e
  unfold restricted
  simp only [run_root]
  rw [← e, ← State.tr_smul]
  unfold State.tr
  refine finsum_le_finsum ((F.shift _).finite_sub ..) (F.finite_sub .ref (fun x => 2 * ρ (x ⊓ U))) fun i => ?_
  refine sub_le_sub ?_ ?_
  · simpa using s.shift (i + -a)
  rw [State.ref_apply]
  split <;> simp [hb, s.half]

include s hp in
private lemma charge :
    Charge h t v (fun w => (G w).tr ρ - (a+100:ℝ) * ρ ⊤) z d := by
  have : Nonempty Node := ⟨root⟩
  have mv := ord_states_moves hp F
  have act := (ord_active hp).states
  have nv (w) : 0 ≤ v w := act.nonneg _
  have dn (w u) : -((G w).d1 (G u) ρ + t * v u) ≤ 0 :=
    neg_nonpos.mpr (add_nonneg (State.d1_nonneg ..) (mul_nonneg (by positivity) (nv u)))
  have lo (w u) : -((G w).d1 (G u) ρ + t * v u) ≤ d w :=
    le_ciSup (f := fun u => -((G w).d1 (G u) ρ + t * v u)) ⟨0, by rintro _ ⟨_,rfl⟩; apply dn⟩ u
  refine ⟨mv.sub_const _, ?_, ?_, ?_, ?_, ?_, nv, ?_⟩
  · exact F.tr_harmonic _ fun x => (ord_moves hp (x ⊓ U)).harmonic
  · intro w hw
    have e (x : L) : (ord S).run w (x ⊓ U) = ⊥ :=
      bot_unique (((ord S).run_mono w inf_le_right).trans (s.fail w hw).le)
    have : z w = 0 := by simp [restricted, State.tr, e]
    rw [this, neg_zero]
    exact ciSup_le (dn w)
  · intro w hw
    refine ciSup_le fun u => ?_
    have e := s.win w hw
    linear_combination
      s.displaced w hw u + (restored S F U w e).d1_triangle (G w) (G u) ρ +
      restored_gap S ρ F U w e
  · intro w
    have e := lo w w
    rw [State.d1_self] at e
    linarith
  · intro w
    have lip (b) : d b ≤ d w + (G w).d1 (G b) ρ := by
      refine ciSup_le fun u => ?_
      linear_combination lo w u + (G w).d1_triangle (G b) (G u) ρ
    have e := step_le (w:=w) (f:=d) (lip w.left) (lip w.right)
    dsimp only at e
    rw [State.d1_comm, State.d1_of_le _ ((ord S).states.left_le w F),
      State.d1_of_le _ ((ord S).states.le_right w F), mv.left, mv.right] at e
    linear_combination
      e + d w * w.prob_add - v w * w.jump +
        2 * mul_le_mul_of_nonneg_right w.jump_le (nv w)
  · intro w
    apply le_trans _ (step_const (v w) w).le
    exact step_le (act.left_le w F) (act.right_le w F)

include hp in
lemma pressure_ge {N m b}
    (s : SlitAt S ρ F (radius m b) (blockEnd m b) U a)
    (hb : ρ ⊥ = 0) (ht : 0 < ρ ⊤) (hn : blockEnd m b ≤ N) :
    1 ≤ pressure N m b (b+1) (activity (ord S) ρ (boundary S ρ) F) := by
  unfold activity
  rw [pressure_div, le_div_iff₀ ht]
  have e := (s.charge hp).bound hn
  simp only [run_root] at e
  linarith [s.restricted_root hb]

end SlitAt
end OAI.NumberTheory.Langlands.LatticeModifications.Walk
