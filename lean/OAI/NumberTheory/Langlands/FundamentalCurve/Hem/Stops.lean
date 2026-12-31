module

public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-! Finite partition of duration fractions for the marked endpoint calculation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open scoped unitInterval

variable {J : Type}

/-- Fractional ages cutting [0, 1] into pieces (grades). -/
structure Stops where
  n : ℕ
  atFin : Fin (n + 1) → I
  start : atFin 0 = 0
  stop : atFin (Fin.last n) = 1
  mono : Monotone atFin

/-- Mask for an age just *above* x; `true` if this age is in the marked prefix. -/
def mask (μ : J → I) (x : I) : J → Bool := fun j => decide (μ j ≤ x)

/-- Either full prefix (`true`) or empty (`false`). -/
def binary (c : J → Bool) : J → I := fun j => if c j then 0 else 1

namespace Stops

variable (s : Stops)

def a (i : Fin s.n) : I := s.atFin i.castSucc
def b (i : Fin s.n) : I := s.atFin i.succ

theorem le (i : Fin s.n) : s.a i ≤ s.b i :=
  s.mono Fin.castSucc_lt_succ.le

/-- No marker in the interior of a piece. -/
def Fits (μ : J → I) : Prop :=
  ∀ i j, μ j ≤ s.a i ∨ s.b i ≤ μ j

/-- Weight grade values by relative durations. -/
def total (μ : J → I) (f : (J → Bool) → ℝ) : ℝ :=
  ∑ i, ((s.b i : ℝ) - (s.a i : ℝ)) * f (mask μ (s.a i))

theorem telescope (g : I → ℝ) :
    ∑ i, (g (s.a i) - g (s.b i)) = g 0 - g 1 := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, ← s.start, ← s.stop]
  exact (Fin.sum_univ_castSucc (g ∘ s.atFin)).symm.trans (Fin.sum_univ_succ _)

def single : Stops where
  n := 1
  atFin i := if i = 0 then 0 else 1
  start := by simp
  stop := by rw [ite_eq_right Fin.last_pos.ne']
  mono := by
    intro i j h
    dsimp only
    split
    · exact bot_le
    rename_i hi
    rw [ite_eq_right (((Fin.zero_le i).lt_of_ne (Ne.symm hi)).trans_le h).ne']

theorem single_fits (c : J → Bool) : single.Fits (binary c) := by
  intro i j
  unfold binary
  split
  · exact Or.inl bot_le
  · exact Or.inr le_top

theorem single_total (c : J → Bool) (f) : single.total (binary c) f = f c := by
  have e : mask (binary c) 0 = c := by
    ext j
    cases h : c j <;> simp [mask, binary, h]
  erw [total, Fin.sum_univ_one]
  change ((1 : ℝ) - 0) * f (mask (binary c) 0) = f c
  rw [e, sub_zero, one_mul]

theorem exists_fit [Finite J] (μ : J → I) : ∃ s : Stops, s.Fits μ := by
  let := Fintype.ofFinite J
  let t := insert 0 (insert 1 (Finset.univ.image μ))
  have z : (0 : I) ∈ t := Finset.mem_insert_self ..
  have u : (1 : I) ∈ t := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  obtain ⟨n, h⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨_, z⟩).ne'
  let g := t.orderIsoOfFin h
  let f := fun i => (g i).val
  have m : Monotone f := g.monotone
  have r : ∀ x ∈ t, ∃ i, f i = x := by
    intro x hx
    exact ⟨_, congrArg Subtype.val (g.apply_symm_apply ⟨x, hx⟩)⟩
  refine ⟨⟨n, f, ?_, ?_, m⟩, ?_⟩
  · obtain ⟨i, hi⟩ := r _ z
    exact bot_unique ((m (Fin.zero_le i)).trans_eq hi)
  · obtain ⟨i, hi⟩ := r _ u
    exact top_unique (hi.symm.trans_le (m (Fin.le_last i)))
  · intro i j
    obtain ⟨k, hk⟩ := r (μ j) <| Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [← hk]
    rcases le_or_gt k i.castSucc with l | l
    · exact Or.inl (m l)
    · exact Or.inr (m (show i.succ ≤ k from l))

end Stops

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
