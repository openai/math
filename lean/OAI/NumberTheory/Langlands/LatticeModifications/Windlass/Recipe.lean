module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Expansion

/-!
# A panel recipe

First enlarge by the read line. Then use the lattices
`R + t^j S` in the polar construction, `j` decreasing from `b`
to 0. In an adapted frame this is a coordinatewise max.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

variable {n : ℕ} {E I : Type} [DecidableEq I]

/-- Read exponent. -/
def mark (r i : I) : ℤ := if i = r then 1 else 0

structure Recipe (w : Weights n E I) (s : Stroke n E) where
  read : I
  c : ℤ
  b : ℕ
  start i : s.span w i + c - b ≤ mark read i
  finish i : mark read i ≤ s.span w i + c

namespace Recipe

variable {w : Weights n E I} {s : Stroke n E} (a : Recipe w s)

/-- `none` = read; `some j` = moving from j+1 to j (reverse order). -/
abbrev Jump := Option (Fin a.b)

/-- Stage j, from b down to zero. -/
def stage (j : ℕ) (i : I) : ℤ :=
  max (mark a.read i) (s.span w i + a.c - j)

lemma stage_start (i : I) : a.stage a.b i = mark a.read i :=
  max_eq_left (a.start i)

lemma stage_end (i : I) : a.stage 0 i = s.span w i + a.c := by
  simp [stage, max_eq_right (a.finish i)]

def expansion : a.Jump → Expansion I
  | none => ⟨0, mark a.read, fun i => by simp only [mark, Pi.zero_apply]; split <;> decide⟩
  | some j => ⟨a.stage (j.val+1), a.stage j, fun i => by simp only [stage]; omega⟩

lemma moves_read (i : I) :
    (a.expansion none).Moves i ↔ i = a.read := by
  by_cases h : i = a.read <;> simp [Expansion.Moves, expansion, mark, h]

lemma moves_some (i : I) (j : Fin a.b) :
    (a.expansion (some j)).Moves i ↔ mark a.read i < s.span w i + a.c - j.val := by
  simp only [Expansion.Moves, expansion, stage]
  omega

section

variable [Fintype I] [Fintype E] (w s)

def margin : ℕ :=
  Finset.univ.sup fun x : I × E × Fin n => (w x.1 x.2.1 x.2.2).natAbs

omit [DecidableEq I] in
lemma span_margin (i : I) : (s.span w i).natAbs ≤ margin w := by
  have h : (w i s.wire s.shaft).natAbs ≤ margin w :=
    Finset.le_sup (f := fun x : I × E × Fin n => (w x.1 x.2.1 x.2.2).natAbs)
      (Finset.mem_univ (i, s.wire, s.shaft))
  cases d : s.step.down <;> simpa [Stroke.span, Stroke.spin, d] using h

/-- One choice (with uniform c and b). -/
def padded (r : I) : Recipe w s where
  read := r
  c := margin w + 1
  b := 2 * margin w + 1
  start i := by have := span_margin w s i; unfold mark; split <;> omega
  finish i := by have := span_margin w s i; unfold mark; split <;> omega

end

end Recipe

namespace Beam

open Step Step.Edge

variable [DecidableEq E] [Fintype I]
  {w : Weights n E I} {C : Cell} (B : Beam w C) (s : Stroke n E)

/-- Residual invariance of the read line. -/
def Holds (r : I) : Prop :=
  ∀ (x : s.step.Edge C.t) (i : I), i ≠ r → C.t ∣ B.whole (src x) i r

lemma stable_of_holds {r : I} (h : B.Holds s r) :
    B.Stable s (mark r) := by
  intro x i j
  by_cases le : mark r j ≤ mark r i
  · exact mul_mem (C.pow_mem (sub_nonneg.mpr le)) ⟨_,rfl⟩
  have hij : j = r ∧ i ≠ r := by
    unfold mark at le
    split_ifs at le <;> simp at le
    exact ⟨by assumption, by assumption⟩
  rcases hij with ⟨rfl,hi⟩
  obtain ⟨a,e⟩ := h x i hi
  refine ⟨a, ?_⟩
  rw [e, map_mul, ← C.pow_one, ← mul_assoc, ← C.pow_add]
  simp [mark, hi]

lemma stable_stage (a : Recipe w s) (h : B.Holds s a.read) (j : ℕ) :
    B.Stable s (a.stage j) :=
  (B.stable_of_holds s h).max (((B.stable_span s).shift a.c).shift (-j))

lemma stable_expansion (a : Recipe w s) (h : B.Holds s a.read) :
    ∀ j, (a.expansion j).Stable B s
  | none => ⟨B.stable_zero s, B.stable_of_holds s h⟩
  | some _ => ⟨B.stable_stage s a h _, B.stable_stage s a h _⟩

end Beam

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
