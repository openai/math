module

public import OAI.NumberTheory.RankCircuits.Assembly.Price

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology


namespace Recipe

abbrev Run (d : Recipe) := Fin d.N
abbrev Reg (d : Recipe) := Option d.Run

variable (d : Recipe)

def tag (j : d.Run) : ℝ := j.val + 1

def load (j : d.Run) := d.tag j / d.N
def peak (j : d.Run) := (d.tag j + 3) / d.N

lemma tag_range (j : d.Run) : 1 ≤ d.tag j ∧ d.tag j ≤ d.N := by
  unfold tag; exact ⟨by simp,by exact_mod_cast (show j.val+1 ≤ d.N from j.isLt)⟩

lemma load_range (j : d.Run) : 0 < d.load j ∧ d.load j ≤ 1 := by
  have ht := d.tag_range j
  exact ⟨div_pos (by linarith) (by linarith), div_le_one_of_le₀ ht.2 (by linarith)⟩

lemma peak_sq (j : d.Run) :
    d.peak j ^ 2 ≤ d.load j ^ 2 + 15 * d.tag j / d.N^2 := by
  unfold peak load
  rw [div_pow,div_pow,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [(d.tag_range j).1]

lemma sum_tag : ∑ j : d.Run, d.tag j = d.N * ((d.N:ℝ)+1)/2 := by
  suffices ∀ n : ℕ, ∑ j : Fin n, ((j.val:ℝ)+1) = n * ((n:ℝ)+1)/2 from this _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring


/-- Sum of post-weight loads squared. -/
def wind : ℝ := (d.N+1)/(2*d.N)

lemma wind_eq : ∑ j : d.Run, (d.load j)^2 / d.tag j = d.wind := by
  have := d.casts
  have hn : 0 < (d.N:ℝ) := by linarith
  have e (j : d.Run) : (d.load j)^2 / d.tag j = d.tag j / d.N^2 := by
    unfold load
    have ht : 0 < d.tag j := by linarith [(d.tag_range j).1]
    field_simp
  simp_rw [e,← Finset.sum_div,d.sum_tag]
  unfold wind; field_simp

lemma wind_bounds : 1/2 ≤ d.wind ∧ d.wind ≤ 1 ∧ (2-2/d.N)*d.wind ≤ 1 := by
  have h : (0:ℝ) < d.N := by linarith [d.casts]
  unfold wind
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith [d.casts]

lemma load_sum : ∑ j : d.Run, d.load j / d.tag j = 1 := by
  have hn : (0:ℝ) < d.N := by linarith [d.casts]
  have e (j : d.Run) : d.load j / d.tag j = 1/d.N := by
    unfold load
    have ht : 0 < d.tag j := by linarith [(d.tag_range j).1]
    field_simp
  simp_rw [e]
  simp [Run,mul_inv_cancel₀ hn.ne']


lemma peak_sum :
    ∑ j : d.Run, (d.peak j)^2 / d.tag j ≤ d.wind * (1 + 30 / d.N) := by
  have hn : (0:ℝ) < d.N := by linarith [d.casts]
  calc
    _ ≤ ∑ j : d.Run, ((d.load j)^2/d.tag j + 15/d.N * (d.load j/d.tag j)) :=
      Finset.sum_le_sum fun j _ => by
        apply (div_le_div_of_nonneg_right (d.peak_sq j)
          (by linarith [(d.tag_range j).1])).trans
        unfold load
        apply le_of_eq
        ring
    _ = d.wind + 15/d.N * 1 := by rw [Finset.sum_add_distrib, wind_eq, ← Finset.mul_sum,load_sum]
    _ ≤ _ := by linear_combination (30/(d.N:ℝ))*d.wind_bounds.1

/-- ENG activation probability. -/
def pulse : d.Reg → ℝ
  | none => 1/4
  | some j => d.load j / 4

/-- Radius / ε. -/
def radius (q : Strip) : d.Reg → ℝ
  | none => q.store
  | some _ => q.D d

def alpha (q : Strip) (j : d.Reg) := d.pulse j / (2 * d.radius q j)

lemma pulse_range (j : d.Reg) : 0 < d.pulse j ∧ d.pulse j ≤ 1/4 := by
  cases j with
  | none => norm_num [pulse]
  | some j => simp only [pulse]; constructor <;> linarith [d.load_range j]

lemma radius_pos (q : Strip) (j : d.Reg) : 0 < d.radius q j := by
  cases j
  · exact q.store_pos
  · exact q.D_pos d


lemma alpha_none (q : Strip) : d.alpha q none = q.α := q.α_eq.symm

lemma alpha_some (q : Strip) (j : d.Run) :
    d.alpha q (some j) = d.tag j * q.α := by
  rw [alpha,pulse,load,radius,q.α_eq,q.scale d]
  ring

/-- Vertical marker charge factor allowance. -/
def rush : d.Reg → ℝ
  | none => 16 * d.fee
  | some j => d.peak j ^ 2
