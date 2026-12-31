module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Arena
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Ticket
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BTMetric
import OAI.Combinatorics.Langlands.GapSup

/-!
# Pressure contraction under common grading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open Combinatorics.Langlands

open Annuli _root_.Filter Topology Finset
open scoped Classical

section
variable {X I J : Type*} [SemilatticeSup X]

/-- Finite join with a baseline. -/
def pile (b : X) (s : Finset I) (f : I → X) : X :=
  s.fold (· ⊔ ·) b f

theorem pile_le_iff (b : X) (s : Finset I) (f : I → X) (z : X) :
    pile b s f ≤ z ↔ b ≤ z ∧ ∀ i ∈ s, f i ≤ z := by
  induction s using Finset.induction with
  | empty => simp [pile]
  | insert i s hi ih =>
    rw [pile, fold_insert hi, sup_le_iff, ← pile, ih, forall_mem_insert, and_left_comm]

theorem pile_base (b : X) (s : Finset I) (f : I → X) : b ≤ pile b s f :=
  ((pile_le_iff ..).mp le_rfl).1

theorem pile_entry (b : X) {s : Finset I} (f : I → X) {i} (h : i ∈ s) :
    f i ≤ pile b s f := ((pile_le_iff ..).mp le_rfl).2 i h

@[simp] theorem pile_empty (b : X) (f : I → X) : pile b ∅ f = b := by simp [pile]

theorem pile_insert [DecidableEq I] (b : X) (s : Finset I) (f : I → X) (i) :
    pile b (insert i s) f = f i ⊔ pile b s f := by
  apply eq_of_forall_ge_iff
  intro z
  rw [sup_le_iff,pile_le_iff,pile_le_iff,forall_mem_insert,and_left_comm]


theorem pile_image [DecidableEq J] (b : X) (s : Finset I) (g : I → J) (f : J → X) :
    pile b (s.image g) f = pile b s (fun i => f (g i)) := by
  apply eq_of_forall_ge_iff
  intro z
  simp only [pile_le_iff, forall_mem_image]

end

section
variable {X I : Type*} [Lattice X] [Ranked X]

theorem pile_gap_le (b y : X) (hy : b ≤ y) (s : Finset I) (f : I → X) :
    gap (pile b s f) y ≤ ∑ i ∈ s, gap (f i) y := by
  induction s using Finset.induction with
  | empty => rw [pile_empty, gap_eq_zero.mpr hy, sum_empty]
  | insert i s hi ih =>
    rw [pile_insert, sum_insert hi]
    exact (gap_sup₂_left ..).trans (add_le_add le_rfl ih)

theorem pile_sub_le (b : X) (s : Finset I) (f g : I → X) :
    rk (pile b s f) - rk (pile b s g) ≤ ∑ i ∈ s, gap (f i) (g i) := by
  calc
    _ ≤ gap (pile b s f) (pile b s g) := sub_le_sub le_rfl (rk_mono inf_le_right)
    _ ≤ _ := (pile_gap_le _ _ (pile_base ..) _ _).trans
      (sum_le_sum fun i hi => gap_anti_right (pile_entry b g hi) _)

end


variable {a : Arena}

namespace Arena

open Langlands

private theorem gap_right (x : a.X) (y z : a.Y) :
    gap (a.P.mul x y) (a.P.mul x z) = BT.mass a.X * gap y z := by
  rw [gap, ← a.P.mul_inf, a.P.mul_rank, gap]

private theorem gap_left (x z : a.X) (y : a.Y) :
    gap (a.P.mul x y) (a.P.mul z y) = gap x z := by
  rw [gap, ← a.P.inf_mul, a.P.rank_mul, a.mass, mul_one, gap]

theorem interp_right [BT.AptAPI.{0}] (x : a.X) (y z : a.Y) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    a.P.mul x (interp y z t) = interp (a.P.mul x y) (a.P.mul x z) t := by
  apply le_antisymm
  · apply (BT.isGLB_interp _ _ ht ht').2
    rintro _ ⟨s, rfl⟩
    dsimp only
    rw [← a.P.mul_shift, ← a.P.mul_shift, ← a.P.mul_sup]
    exact a.P.mul_mono le_rfl ((BT.isGLB_interp _ _ ht ht').1 ⟨s, rfl⟩)
  · apply (BT.isLUB_interp _ _ ht ht').2
    rintro _ ⟨s, rfl⟩
    dsimp only
    rw [← a.P.mul_shift, ← a.P.mul_shift, ← a.P.mul_inf]
    exact a.P.mul_mono le_rfl ((BT.isLUB_interp _ _ ht ht').1 ⟨s, rfl⟩)


variable {I : Type} [Fintype I]

/-- Pressure including baseline term (if not using rank-zero baseline,
replace by difference to baseline). -/
def pipe (x : I → a.X) (y : Option I → a.Y) : a.Z :=
  pile (a.P.mul 0 (y none)) univ (fun i => a.P.mul (x i) (y (some i)))

def gauge (x : I → a.X) (y : Option I → a.Y) : ℝ :=
  rk (pipe x y) - rk (a.P.mul 0 (y none))

private theorem gauge_le (x : I → a.X) {y : Option I → a.Y} {C}
    (h : ∀ i j, dist (y i) (y j) ≤ C) :
    gauge x y ≤ ∑ i, (gap (x i) 0 + BT.mass a.X * C) := by
  calc
    _ ≤ gap (pipe x y) (a.P.mul 0 (y none)) := sub_le_sub le_rfl (rk_mono inf_le_right)
    _ ≤ _ := (pile_gap_le _ _ le_rfl _ _).trans (sum_le_sum fun i _ => by
      refine (gap_triangle _ (a.P.mul 0 (y (some i))) _).trans ?_
      rw [gap_left, gap_right]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ BT.mass_nonneg)
      refine (BTMetric.gap_le_dist ..).trans ?_
      rw [a.mass, Real.sqrt_one, one_mul]
      exact h _ _)

variable [BT.AptAPI.{0}]

private theorem gauge_interp (x : I → a.X) {y b c : Option I → a.Y} {t}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (h : ∀ i, interp (b i) (c i) t = y i) :
    gauge x y ≤ (1-t) * gauge x b + t * gauge x c := by
  have hp : pipe x y ≤ interp (pipe x b) (pipe x c) t := by
    apply (pile_le_iff ..).mpr
    constructor
    · rw [← h, interp_right _ _ _ ht ht']
      exact BT.interp_mono (pile_base ..) (pile_base ..) t
    · intro i hi
      rw [← h, interp_right _ _ _ ht ht']
      apply BT.interp_mono
      · exact pile_entry _ (fun i => a.P.mul (x i) (b (some i))) hi
      · exact pile_entry _ (fun i => a.P.mul (x i) (c (some i))) hi
  have hi := rk_mono hp
  rw [BT.rk_interp _ _ ht ht'] at hi
  unfold gauge
  rw [← h none, interp_right _ _ _ ht ht', BT.rk_interp _ _ ht ht']
  linarith only [hi]

/-- Grading does not increase pressure. -/
theorem gauge_grade (x : I → a.X) {H : Type} [MetricSpace H] [CAT0 H]
    {put : H → a.Y} (hp : Isometry put)
    {y z : Option I → H} (h : Toward y z) :
    gauge x (put ∘ z) ≤ gauge x (put ∘ y) := by
  obtain ⟨C,hC⟩ := h
  let g t := (1-t)*gauge x (put ∘ y) + t * (∑ i, (gap (x i) 0 + BT.mass a.X * C))
  rw [← show g 0 = gauge x (put ∘ y) by simp [g]]
  refine ge_of_tendsto ((show Continuous g by unfold g; fun_prop).continuousWithinAt
    (s := Set.Ioi 0)) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  obtain ⟨e,he,h⟩ := hC t ht
  refine (gauge_interp (b := put ∘ y) (c := put ∘ e) x ht.1.le ht.2 ?_).trans ?_
  · intro i
    rw [Function.comp_apply, Function.comp_apply, ← hp.interp, h]; rfl
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (gauge_le _ fun i j => (hp.dist_eq ..).trans_le (he i j)) ht.1.le)

end Arena
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
