module

public import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Greedy spanning by available columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion

open scoped Ac

variable {C : Ac} [Abel C] (ℓ : Length C ℝ) {ι : Type*} {X : ι → C} {Y : C}

theorem range_le_desc [Finite ι] (f : ∀ i, Mor (X i) Y) (i : ι) :
    (f i).range ≤ (bipro.desc f).range := by
  simpa using Mor.range_seq_le (bipro.incl _ i) (bipro.desc f)

theorem desc_le_iff [Finite ι] {f : ∀ i, Mor (X i) Y} {S : Sb Y} :
    (bipro.desc f).range ≤ S ↔ ∀ i, (f i).range ≤ S := by
  refine ⟨fun h i => (range_le_desc _ i).trans h, fun h => ?_⟩
  let := Fintype.ofFinite ι
  rintro _ ⟨x,rfl⟩
  rw [bipro.desc_apply]
  exact S.sum_mem fun i _ => h i ⟨_, rfl⟩

theorem rank_desc_le_sum [Fintype ι] (f : ∀ i, Mor (X i) Y) :
    ℓ.rk (bipro.desc f) ≤ ∑ i, ℓ.rk (f i) := by
  rw [← ℓ.rk_bipro_map f]
  simpa [bipro.map_desc] using ℓ.rk_seq_le_left (bipro.map f) (bipro.desc fun _ => aid Y)

section
variable [Finite ι] {P : ι → Type*} (col : ∀ i, P i → Mor (X i) Y)

/-- Greedy spanning: below target length one can make progress δ with
one column. Allow n columns at *each* index (no need to pick which
indices in advance). -/
theorem greedy (init : ∀ i, P i) {t δ : ℝ}
    (gain : ∀ S : Sb Y, ℓ.sb S < t → ∃ i x, δ ≤ ℓ.rk (col i x ≫ₐ S.proj))
    (n : ℕ) :
    ∃ a : ∀ j : ι × Fin n, P j.1,
      min t (n * δ) ≤ ℓ.rk (bipro.desc fun j => col j.1 (a j)) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun j => init j.1, min_le_of_right_le ?_⟩
    rw [Nat.cast_zero, zero_mul]
    exact ℓ.nonneg _
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    let S := (bipro.desc fun j => col j.1 (a j)).range
    change min _ _ ≤ ℓ.sb S at ha
    let grow (b : ∀ i, P i) (j : ι × Fin (n+1)) : P j.1 :=
      Fin.cases (b j.1) (fun k => a (j.1,k)) j.2
    let T (b : ∀ i, P i) := (bipro.desc fun j => col j.1 (grow b j)).range
    have sub (b) : S ≤ T b := by
      refine desc_le_iff.mpr ?_
      rintro ⟨i,k⟩
      simpa only [grow, Fin.cases_succ] using
        range_le_desc (fun j => col j.1 (grow b j)) (i,k.succ)
    rcases le_or_gt t (ℓ.sb S) with h|h
    · exact ⟨grow init, min_le_of_left_le (h.trans (ℓ.sb_mono (sub _)))⟩
    replace ha := (min_le_iff.mp ha).resolve_left h.not_ge
    obtain ⟨i,x,hx⟩ := gain S h
    let b := Function.update init i x
    refine ⟨grow b, min_le_of_right_le ?_⟩
    have cx : (col i x).range ≤ T b := by
      have k : grow b (i,0) = x := by simp [grow, b]
      rw [← k]
      exact range_le_desc (fun j => col j.1 (grow b j)) (i,0)
    have step : δ ≤ ℓ.sb (S.proj.push (T b)) := by
      refine hx.trans (ℓ.sb_mono ?_)
      rw [Mor.range_seq]
      exact Mor.push_mono _ cx
    change _ ≤ ℓ.sb (T b)
    rw [← ℓ.sb_push_add S.proj, Sb.ker_proj, inf_of_le_right (sub b), Nat.cast_succ]
    linarith only [step, ha]

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion
