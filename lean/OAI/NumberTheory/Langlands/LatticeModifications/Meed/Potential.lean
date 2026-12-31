module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Cycles
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig.Stable
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt

/-!
# Clearing denominators of state potentials modulo constants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open Hasse Hasse.Sig Finset

variable {b n : ℕ} {s : Sig b n} {A : Type*} [AddCommGroup A]

def debt (q : ℕ) (a : s.State → A) (x : s.State) :=
  q • a x - ∑ j, a (s.go x j)

private def grad (a : s.State → A) (i : s.Jump) := a i.hi - a i.lo

private lemma partial_path (a : s.State → A) (x : s.State) :
    ∑ i : s.Jump with i.hi ≤ x, grad a i = a x - a ⊥ := by
  classical
  induction x using (measure s.rank).wf.induction with
  | h x ih =>
    rcases (bot_le (a := x)).eq_or_lt with eq | lt
    · subst x
      rw [sub_self]
      exact sum_eq_zero (fun i hi => False.elim ((bot_le.trans_lt i.lt).not_ge
        (mem_filter.mp hi).2))
    let j : s.Jump := ⟨x, lt⟩
    have e : ({i | i.hi ≤ x} : Finset s.Jump) =
        (insert j ({i | i.hi ≤ j.lo} : Finset s.Jump) : Finset s.Jump) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      change i.hi ≤ j.hi ↔ _
      constructor
      · intro h
        exact h.eq_or_lt.imp Jump.ext Jump.le_lo
      · rintro (rfl|l)
        · exact le_rfl
        exact l.trans j.lt.le
    rw [e, sum_insert (by simp [j.lt.not_ge]), ih j.lo j.lt, grad]
    exact sub_add_sub_cancel ..

private lemma path (a : s.State → A) :
    ∑ i : s.Jump, grad a i = a ⊤ - a ⊥ := by
  simpa using partial_path a ⊤

private lemma shift (h : s.Stable) (q : ℕ) (a : s.State → A) (i : s.Jump) :
    grad (debt q a) i = q • grad a i - grad a (h.perm i) := by
  unfold grad debt
  rw [sub_sub_sub_comm, ← smul_sub, ← sum_sub_distrib,
    sum_eq_single_of_mem _ (mem_univ (h.helper i)), h.go_hi, h.go_lo]
  intro j _ hj
  rw [h.go_eq i hj, sub_self]

lemma debt_ends (h : s.Stable) (q : ℕ) (a : s.State → A) :
    debt q a ⊤ - debt q a ⊥ = q • (a ⊤ - a ⊥) - (a ⊤ - a ⊥) := by
  rw [← path]
  simp_rw [shift h]
  rw [sum_sub_distrib, ← smul_sum, Equiv.sum_comp h.perm, path]

private lemma jump_card (s : Sig b n) : Fintype.card s.Jump ≤ n := by
  let f : s.Jump → Fin n := fun i =>
    ⟨s.rank i.lo, (show s.rank i.lo < s.rank i.hi from i.lt).trans_le (s.rank_le _)⟩
  have inj : Function.Injective f := by
    intro i j h
    have e : i.lo = j.lo := s.rank_injective (congrArg Fin.val h)
    refine Jump.ext (le_antisymm (not_lt.mp fun lt => ?_) (not_lt.mp fun lt => ?_))
    · exact j.lt.not_ge ((Jump.le_lo lt).trans_eq e)
    · exact i.lt.not_ge ((Jump.le_lo lt).trans_eq e.symm)
  simpa using Fintype.card_le_of_injective _ inj

variable {q : ℕ}

lemma debt_clear (h : s.Stable) (hq : 1 < q) (a : s.State → A) (zero : ∀ i, debt q a i = 0)
    (ends : a ⊤ = a ⊥) :
    denom q n • (q • a ⊤ - (2*b) • a ⊤) = 0 := by
  have rel (i) : q • grad a i = grad a (h.perm i) := by
    rw [← sub_eq_zero, ← shift, grad, zero, zero, sub_self]
  have kill := extinguish hq (jump_card s) h.perm _ rel (by rw [path, ends, sub_self])
  have same (i) : denom q n • a i = denom q n • a ⊤ := by
    rw [ends, ← sub_eq_zero, ← smul_sub, ← partial_path, smul_sum]
    exact sum_eq_zero (fun j _ => kill j)
  have key : q • a ⊤ = ∑ j, a (s.go ⊤ j) := sub_eq_zero.mp (zero ⊤)
  rw [key, smul_sub, smul_sum, sum_congr rfl (fun _ _ => same _),
      sum_const, card_univ, Fintype.card_fin, smul_comm (2*b), sub_self]

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
