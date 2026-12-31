module

public import OAI.NumberTheory.Langlands.Split.Steps.SplitSteps
public import OAI.NumberTheory.Langlands.SplitBasic
public import OAI.NumberTheory.Langlands.Sb.Project

/-!
# Split from complementary chains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Split

open scoped Ac

variable {C : Ac} [Abel C] {X : C} {n : ℕ}

/-- Two opposed chains, stationary from n on. -/
structure Opposed (X : C) (n : ℕ) where
  lo : ℕ → Sb X
  hi : ℕ → Sb X
  mono : Monotone lo
  anti : Antitone hi
  compl (i) : IsCompl (lo i) (hi i)
  first : hi 0 = ⊤
  last : lo n = ⊤

namespace Opposed

variable (s : Opposed X n)

/-- Increasing projectors. -/
def steps : Steps X n where
  cut i := (s.lo i).project _ (s.compl i)
  first := by apply Mor.ext; intro; rw [Mor.zero_apply, Sb.project_eq_zero, s.first]; simp
  last := by apply Mor.ext; intro; rw [Mor.aid_apply, Sb.project_eq_self, s.last]; simp
  seq i j := by
    apply Mor.ext
    intro x
    rw [Mor.seq_apply]
    rcases le_total i j with h|h
    · rw [min_eq_left h, Sb.project_eq_self]
      exact s.mono h (Sb.project_mem _ _)
    · rw [min_eq_right h]
      have := s.anti h (Sb.sub_project_mem (s.compl i) x)
      rw [← Sb.project_eq_zero (s.compl j), Mor.map_sub, sub_eq_zero] at this
      exact this.symm

/-- Split by layers. -/
def split : Split X (Fin n) := s.steps.split

theorem proj (i : ℕ) :
    s.split.proj {j | j.val < i} = s.steps.cut i :=
  s.steps.atom_ext fun j => by
    classical
    change _ ≫ₐ s.steps.proj _ = _
    rw [Steps.atom_cut, Steps.atom_proj]
    simp

theorem part_lo (i : ℕ) : s.split.part {j | j.val < i} = s.lo i := by
  rw [part, proj]
  exact Sb.range_project (s.compl _)

theorem part_hi (i : ℕ) : s.split.part {j | j.val < i}ᶜ = s.hi i := by
  rw [← ker_proj, proj]
  exact Sb.ker_project (s.compl _)

theorem ker_proj_layer (i : Fin n) :
    (s.split.proj {i}).ker = s.lo i ⊔ s.hi (i.val + 1) := by
  rw [ker_proj, ← s.part_lo, ← s.part_hi, ← s.split.part_union]
  congr 1
  ext j
  simp
  omega

end Opposed

end OAI.NumberTheory.Langlands.Split
