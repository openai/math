module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Tile


/-!
# Invoice peeling recurrence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open Finset

variable {ι : Type} {k : ℕ}

section
variable [Fintype ι] (e : Fin k ↪ ι)

open Classical in
/-- Vertices present after peeling all paid slots except first n. -/
def stage (n : ℕ) : Finset ι := {i | ∀ j, i = e j → j.val < n}

lemma mem_stage {i : ι} {n} : i ∈ stage e n ↔ ∀ j, i = e j → j.val < n := by
  classical
  simp [stage]

lemma mem_stage_zero {i : ι} : i ∈ stage e 0 ↔ i ∉ Set.range e := by
  simp [mem_stage, eq_comm]

lemma here_stage (j : Fin k) (n : ℕ) : e j ∈ stage e n ↔ j.val < n := by
  rw [mem_stage]
  exact ⟨fun h ↦ h _ rfl, fun h _ he ↦ e.injective he ▸ h⟩

lemma succ_stage [DecidableEq ι] (j : Fin k) :
    stage e (j.val + 1) = insert (e j) (stage e j.val) := by
  ext i
  rw [mem_insert]
  by_cases h : i = e j
  · subst i; simp [here_stage]
  rw [or_iff_right h, mem_stage, mem_stage]
  refine forall_congr' fun j' ↦ imp_congr_right fun he ↦ ?_
  have : j'.val ≠ j.val := fun eq ↦ h (Fin.ext eq ▸ he)
  omega

lemma stage_last : stage e k = univ := by ext; simp [mem_stage]

end

/-- Partial sum of charges incurred in order. -/
private def fee (n : ℕ) (c a : Fin k → ℝ) :=
  ∑ j with j.val < n, (∏ i with j < i ∧ i.val < n, a i) * c j

private lemma succ_fee (j : Fin k) (c a : Fin k → ℝ) :
    fee (j.val+1) c a = c j + a j * fee j.val c a := by
  have eq : ({i | i.val < j.val+1} : Finset (Fin k)) =
      insert j ({i | i.val < j.val} : Finset (Fin k)) := by
    ext; simp; omega
  unfold fee
  rw [eq, sum_insert (by simp), mul_sum]
  have emp : ({i | j < i ∧ i.val < j.val+1} : Finset (Fin k)) = (∅ : Finset (Fin k)) := by
    ext; simp
  rw [emp, prod_empty, one_mul]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have := (mem_filter.mp hi).2
  have eq' : ({l | i < l ∧ l.val < j.val+1} : Finset (Fin k)) =
      insert j ({l | i < l ∧ l.val < j.val} : Finset (Fin k)) := by
    ext; simp; omega
  rw [eq', prod_insert (by simp), mul_assoc]

open VTape

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] {t : VTape R G}
  {D : Deck t} (p : ι → Tile D x)

/-- Total kernel for simultaneous payouts. -/
def loss (s : Finset ι) (b : ι → Band) := s.sup fun i ↦ (p i).kern (b i)

variable {p}

lemma Separate.on_loss (h : Separate p) (s : Finset ι) (b : ι → Band) :
    h.wire.on_ (↑s) (loss p s b) :=
  h.wire.sups fun _ hi ↦ h.on_kern hi _

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Coherent R] {P : ι → ι → LProfile G}

lemma sec_subset {s u : Finset ι} {q : ι → t.Seat x} (l : s ⊆ u) :
    t.sec u q P ≤ t.sec s q P :=
  le_sec.mpr fun _ hi _ hj ↦ sec_le (l hi) (l hj)

/-- Executing a peeling order, given estimates for partial-stage
single-kernel losses, upper bounds for payouts, and no loss in final stage. -/
lemma peeling [Fintype ι] (h : Separate p) (e : Fin k ↪ ι)
    {b : ι → Band} {c a : Fin k → ℝ} (a0 : ∀ j, 0 ≤ a j)
    (price : ∀ j, D.pay (p (e j)).w (b (e j)) ≤ a j)
    (base : Disjoint (t.sec (stage e 0) (seats p) P) (loss p (stage e 0) b))
    (one : ∀ j, let s := stage e (j.val+1)
      rk (t.sec s (seats p) P ⊓ (p (e j)).kern (b (e j))) ≤ extra p s * c j) :
    rk (t.sec univ (seats p) P ⊓ loss p univ b) ≤
      extra p univ * ∑ j, (∏ i with j < i, a i) * c j := by
  classical
  suffices ∀ n ≤ k, rk (t.sec (stage e n) (seats p) P ⊓ loss p (stage e n) b) ≤
      extra p (stage e n) * fee n c a by
    simpa [stage_last, fee] using this k le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    rw [disjoint_iff.mp base, Sb.rk_bot]
    simp [fee]
  | succ n ih =>
    intro hn
    let j : Fin k := ⟨n, hn⟩
    have ne : e j ∉ stage e n := by rw [here_stage]; exact lt_irrefl _
    have sub : stage e n ⊆ stage e (n+1) := by
      rw [succ_stage e j]; exact subset_insert ..
    have eq : loss p (stage e (n+1)) b =
        loss p (stage e n) b ⊔ cyl[(p (e j)).e] (D.ker _ (b (e j))) := by
      rw [succ_stage e j, loss, sup_insert, sup_comm]
      rfl
    have ww := (p (e j)).pos
    have m := D.space ww
    rw [eq]
    refine (peel _ _ (m.symm ▸ ww) (sec_subset sub)
      (h.lives_off (h.on_sec _ P) ne) (h.lives_off (h.on_loss (stage e n) b) ne)).trans ?_
    rw [m, succ_fee j, mul_add]
    apply add_le_add (one j)
    refine (mul_le_mul_of_nonneg_left (price j)
      (div_nonneg (rk_nonneg _) ww.le)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (ih (Nat.le_of_succ_le hn)) ww.le) (a0 j)).trans ?_
    rw [succ_stage e j, extra_insert p ne]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
