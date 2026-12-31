module

public import OAI.NumberTheory.Langlands.Law.Branch.Fork
import OAI.NumberTheory.Langlands.NFlag.Slice

/-!
# Comparing two gradings locally

Two total orders agreeing on a coarse order. Total mass of leading terms
in one block is independent of the refinement. Use this observation for
the kernel/image estimate in P4 neutral:tree; conveniently, we can apply
it to the **image** rather than grading through a block subquotient.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open Finset NFlag

namespace NFlag

variable {A : Ac} [Abel A] [Measured A]
  {I K : Type*} [Fintype I]
  {X : I → A}

private theorem sum_head_lower (o : LinearOrder I) (U : Sb (bipro X))
    (s : Finset I) (hs : IsLowerSet (s : Set I)) :
    ∑ i ∈ s, mass (U.head o i) = mass (U ⊓ Sb.face X s) := by
  classical
  simp_rw [mass_sb]
  rw [← (len A).sum_sb_head (U ⊓ Sb.face X s) o]
  simp_rw [U.head_inf_face o hs, Sb.face, Sb.head_prodPi]
  conv_lhs => rw [show s = univ.filter (· ∈ s) by ext; simp]
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> simp [h]


def ShareBlock (X : I → A) (o p : LinearOrder I) (s : Finset I) : Prop :=
  ∀ U : Sb (bipro X), ∑ i ∈ s, mass (U.head o i) = ∑ i ∈ s, mass (U.head p i)

private theorem sum_head_block [LinearOrder K] [DecidableEq K] (o : LinearOrder I) (U : Sb (bipro X))
    (key : I → K) (h : Monotone key) (z : K) :
    ∑ i ∈ univ.filter (fun i => key i = z), mass (U.head o i) =
      mass (U ⊓ Sb.face X ↑(univ.filter fun i => key i ≤ z)) -
      mass (U ⊓ Sb.face X ↑(univ.filter fun i => key i < z)) := by
  have a : IsLowerSet ((univ.filter fun i => key i ≤ z : Finset I) : Set I) := by
    intro i j hij
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact fun e => (h hij).trans e
  have b : IsLowerSet ((univ.filter fun i => key i < z : Finset I) : Set I) := by
    intro i j hij
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact fun e => (h hij).trans_lt e
  rw [← sum_head_lower o U _ a, ← sum_head_lower o U _ b, sum_filter, sum_filter,
    sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (key i) z with e|e|e
  · simp [e, e.le, e.ne]
  · simp [e]
  · simp [e.ne', e.not_ge, e.not_gt]

theorem shareBlock_fiber [LinearOrder K] [DecidableEq K] (o p : LinearOrder I) (key : I → K)
    (ho : ∀ x y, o.le x y → key x ≤ key y)
    (hp : ∀ x y, p.le x y → key x ≤ key y) (z) :
    ShareBlock X o p (univ.filter fun i => key i = z) :=
  fun U => (sum_head_block o U key (fun _ _ => ho _ _) z).trans
    (sum_head_block p U key (fun _ _ => hp _ _) z).symm

variable {o p : LinearOrder I} {s : Finset I}
  {m : ℕ} (F : NFlag m (Sb (bipro X)))

theorem ShareBlock.trace (h : ShareBlock X o p s) :
    ∑ i ∈ s, (F.head o i).tr = ∑ i ∈ s, (F.head p i).tr := by
  unfold tr
  rw [sum_comm, sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => h _

open scoped Ac

variable (a : ∀ i, Mor (X i) (X i))

private theorem head_kernel (U : Sb (bipro X)) (i) :
    mass (U.head o i) ≤ mass (U.head o i ⊓ (a i).ker) +
      mass (((bipro.map a).push U).head o i) := by
  have h : (bipro.map a).Sends U ((bipro.map a).push U) := Mor.sends_iff_push.mpr le_rfl
  rw [add_comm]
  refine le_trans ?_ (add_le_add
    (mass_mono (Mor.sends_iff_push.mp (h.head_map o i))) le_rfl)
  simp only [mass_sb, Length.sb_push_add, le_rfl]



private theorem head_image {d : ℕ} (loss : Loss (bipro.map a) F F d) (i) :
    ∑ j ∈ range m, mass (((bipro.map a).push (F.ge (j+1))).head p i) ≤
      d * len A (X i) + (F.head p i).slice (a i).range := by
  unfold slice
  apply sum_shift_le
  · intro j
    rw [show j+d+1 = j+1+d by omega]
    apply mass_mono
    refine le_inf (Sb.head_mono p (Mor.sends_iff_push.mp (loss _)) i) ?_
    refine (Sb.head_mono p ((bipro.map a).push_mono le_top) i).trans_eq ?_
    rw [Mor.push_top, bipro.range_map, Sb.head_prodPi]
  · exact fun _ => mass_nonneg _
  · exact fun _ => (mass_mono le_top).trans_eq mass_sb_top

theorem ShareBlock.trace_bound (h : ShareBlock X o p s)
    {d : ℕ} (loss : Loss (bipro.map a) F F d) :
    ∑ i ∈ s, (F.head o i).tr ≤
      ∑ i ∈ s, ((F.head o i).slice (a i).ker +
                 (d * len A (X i) + (F.head p i).slice (a i).range)) := by
  simp only [tr, ge_head]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => head_kernel a (F.ge (j+1)) i).trans ?_
  simp only [sum_add_distrib (s := range m)]
  rw [sum_add_distrib, sum_add_distrib (f := fun i => (F.head o i).slice _)]
  apply add_le_add (le_of_eq rfl)
  refine le_trans ?_ (sum_le_sum fun i _ => head_image F a loss i)
  rw [sum_comm, sum_comm (s := s)]
  exact le_of_eq (sum_congr rfl fun _ _ => h _)


omit [Fintype I] [Measured A] in
theorem head_prior_le [Finite I] (F : NFlag m (Sb (bipro X))) (o p : LinearOrder I)
    (i : I) (h : ∀ x, o.le x i → p.le x i) (k) :
    (F.head o i).ge k ≤ (F.head p i).ge k := by
  rw [ge_head, ge_head, Sb.head, Sb.head]
  exact Mor.push_mono _ (inf_le_inf le_rfl (Sb.face_mono fun _ => h _))

end NFlag

namespace Law.Branch

variable {A : Ac} [Abel A] [Measured A] {V : A}
  {m n : ℕ} (F : NFlag m (Sb (copies (Leaves n) V)))

def spread (j : Fin n) (y : Leaves n) : ℝ :=
  (F.head (flipped j) y).tr - (F.head (order n) y).tr

def jump (j : Fin n) (y : Leaves n) : ℝ :=
  (F.head (order n) y).d1 (F.head (flipped j) y)

theorem spread_false (j : Fin n) (y : Leaves n) (hy : y j = false) :
    spread F j y = jump F j y := by
  symm
  apply d1_of_le
  exact F.head_prior_le _ _ _ fun _ h => prior_flip h (by simp [hy])

theorem spread_true (j : Fin n) (y : Leaves n) (hy : y j = true) :
    spread F j y = - jump F j y := by
  rw [spread, jump, d1_comm, d1_of_le, neg_sub]
  exact F.head_prior_le _ _ _ fun _ h => prior_unflip h (by simp [hy])


theorem node_bound
    (a : Leaves n → Mor V V) (d : ℕ) (loss : Loss (bipro.map a) F F d)
    {D : ℝ} (r : Leaves n → ℝ)
    (j : Fin n)
    (hk : ∀ y, (F.head (order n) y).slice (a y).ker ≤
      (1 - r y) * (F.head (order n) y).tr + D * len A V)
    (hi : ∀ y, (F.head (flipped j) y).slice (a y).range ≤
      r y * (F.head (flipped j) y).tr + D * len A V)
    (z : Lex (Leaves n)) {t δ : ℝ}
    (left : ∀ y, node j y = z → y j = false → r y ≤ t)
    (right : ∀ y, node j y = z → y j = true → t + δ ≤ r y) :
    ∑ y ∈ univ.filter (fun y => node j y = z), δ * jump F j y ≤
      ∑ _y ∈ univ.filter (fun y => node j y = z), 2 * (d + 2*D) * len A V := by
  have eq : ShareBlock (fun _ => V) (order n) (flipped j) _ :=
    shareBlock_fiber _ _ _ (fun _ _ => node_mono j) (fun _ _ => node_mono_flip) z
  let s := univ.filter (fun y => node j y = z)
  have lo (y) (h : node j y = z) :
      (2*r y) * spread F j y ≤ (2*t+δ) * spread F j y - δ * jump F j y := by
    have pos : 0 ≤ jump F j y := d1_nonneg ..
    cases hy : y j
    · rw [spread_false F j y hy]; linarith only [mul_le_mul_of_nonneg_right (left y h hy) pos]
    · rw [spread_true F j y hy]; linarith only [mul_le_mul_of_nonneg_right (right y h hy) pos]
  have h := mul_le_mul_of_nonneg_left (eq.trace_bound F a loss) (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_sum, mul_sum] at h
  have e : ∑ y ∈ s, spread F j y = 0 := by
    unfold spread
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (eq.trace F).symm
  have hh : ∑ y ∈ s, 2 * (F.head (order n) y).tr ≤
      ∑ y ∈ s, (2 * (F.head (order n) y).tr + ((2*t+δ) * spread F j y +
        (2 * (d + 2*D) * len A V - δ * jump F j y))) := by
    apply h.trans
    refine sum_le_sum fun y hy => ?_
    have l := lo y (mem_filter.mp hy).2
    unfold spread at l ⊢
    linarith only [l, hk y, hi y]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum _ _ (2*t+δ), e, mul_zero, zero_add,
    sum_sub_distrib] at hh
  exact sub_nonneg.mp ((le_add_iff_nonneg_right ..).mp hh)

end Law.Branch
end OAI.NumberTheory.Langlands

