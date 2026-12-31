module

public import OAI.NumberTheory.Langlands.Prism.LossDiamond
import Mathlib.Tactic.Linarith

/-!
# Addition loss: coarsening, mixed differences, regrouping

## Coarsening a presentation of the same sum

If each summand of `x` lies under a summand of `y`, and the generic sums
are the same, then not just deficits and losses but also tails of `x`
dominate those of `y`.
-/

@[expose] public section

noncomputable section

open OAI.Combinatorics.Langlands OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Prism

open Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] (R : Prism L o)
  {ι κ : Type*} {x : ι → L} {y : κ → L}

/-- Coarser presentation of the same sum. Requires a target even for ⊥. -/
def Coarsens (y : κ → L) (x : ι → L) : Prop :=
  (⨆ j, y j) = (⨆ i, x i) ∧ ∀ i, ∃ j, x i ≤ y j

lemma added_le_coarse (h : Coarsens y x) (w : PosReal) :
    R.added w x ≤ R.added w y := by
  refine iSup_le fun i => ?_
  obtain ⟨j, hj⟩ := h.2 i
  exact (R.rect_mono _ hj).trans (R.rect_le_added ..)

lemma deficit_coarse_le (h : Coarsens y x) (w : PosReal) :
    R.deficit w y ≤ R.deficit w x := by
  rw [deficit, deficit, h.1]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (rk_mono (R.added_le_coarse h w)) _)
    w.property.le

lemma deficit_sub_coarse_mono (h : Coarsens y x) :
    Monotone (fun w => R.deficit w x - R.deficit w y) := by
  intro v w hv
  have hf : Fits w (w.val - v.val) v :=
    ⟨sub_nonneg.mpr hv, le_of_eq (sub_add_cancel ..)⟩
  have hlen := BTWin.layer_len_bound hf (R.added_le_coarse h w)
  rw [R.suffix_added hf.nonneg (sub_add_cancel ..),
    R.suffix_added hf.nonneg (sub_add_cancel ..)] at hlen
  simpa only [deficit, h.1, ← mul_sub, sub_sub_sub_cancel_left] using hlen

variable {R}

lemma FiniteLoss.coarse (hx : R.FiniteLoss x) (h : Coarsens y x) :
    R.FiniteLoss y :=
  finiteLoss_of_bound fun w => (R.deficit_coarse_le h w).trans (hx.deficit_le w)

lemma FiniteLoss.tail_coarse_le (hx : R.FiniteLoss x) (h : Coarsens y x) (w : PosReal) :
    R.loss y - R.deficit w y ≤ R.loss x - R.deficit w x := by
  have : R.deficit w x - R.deficit w y ≤ R.loss x - R.loss y :=
    ge_of_tendsto (hx.tendsto.sub (hx.coarse h).tendsto)
      (eventually_atTop.mpr ⟨w, fun _ hv => R.deficit_sub_coarse_mono h hv⟩)
  linarith only [this]

variable (R) [CutOK L]

private lemma rect_bot_aux (w : PosReal) : R.rect w ⊥ = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by rw [rk_rect, rk_bot, rk_bot])).symm

omit [Ranked L] [CutOK L] in
private lemma le_of_sub (h : ∀ i, x i ≠ ⊥ → ∃ j, x i = y j) :
    (⨆ i, x i) ≤ ⨆ j, y j := by
  refine iSup_le fun i => ?_
  by_cases hi : x i = ⊥
  · rw [hi]; exact bot_le
  obtain ⟨j, hj⟩ := h i hi
  exact hj.trans_le (le_iSup _ _)

private lemma added_sub (h : ∀ i, x i ≠ ⊥ → ∃ j, x i = y j) (w : PosReal) :
    R.added w x ≤ R.added w y := by
  apply le_of_sub
  intro i hi
  obtain ⟨j, hj⟩ := h i fun hb => hi (by rw [hb, rect_bot_aux])
  exact ⟨j, by rw [hj]⟩

lemma deficit_congr (h : ∀ i, x i ≠ ⊥ → ∃ j, x i = y j)
    (k : ∀ j, y j ≠ ⊥ → ∃ i, y j = x i) (w : PosReal) :
    R.deficit w x = R.deficit w y := by
  rw [deficit, deficit, le_antisymm (le_of_sub h) (le_of_sub k),
    le_antisymm (R.added_sub h w) (R.added_sub k w)]

lemma loss_congr (h : ∀ i, x i ≠ ⊥ → ∃ j, x i = y j)
    (k : ∀ j, y j ≠ ⊥ → ∃ i, y j = x i) :
    R.loss x = R.loss y :=
  iSup_congr (R.deficit_congr h k)

lemma deficit_comp_le [Finite ι] (hx : iSupIndep x) (p : κ → ι) (w : PosReal) :
    R.deficit w (fun j => x (p j)) ≤ R.deficit w x := by
  classical
  let z i := if i ∈ Set.range p then x i else ⊥
  have hz : z ≤ x := fun i => by unfold z; split <;> simp
  refine Eq.trans_le (R.deficit_congr ?_ ?_ w) (R.deficit_le_of_le w hx hz)
  · exact fun j _ => ⟨p j, (ite_eq_left (Set.mem_range_self j)).symm⟩
  · intro i hi
    by_cases h : i ∈ Set.range p
    · obtain ⟨j, rfl⟩ := h
      exact ⟨j, ite_eq_left (Set.mem_range_self j)⟩
    exact (hi (ite_eq_right h)).elim

variable {R}

lemma Proper.comp [Finite ι] (hx : R.Proper x) {p : κ → ι} (hp : Function.Injective p) :
    R.Proper (fun j => x (p j)) :=
  ⟨hx.indep.comp hp,
    finiteLoss_of_bound fun w => (R.deficit_comp_le hx.indep p w).trans (hx.deficit_le w)⟩

end OAI.NumberTheory.Langlands.Prism

/-!
## Mixed difference of addition loss

For coordinatewise comparable tuples this difference is exactly the excess
intersection of the two sums (under properness of the maximum tuple).
-/

namespace OAI.NumberTheory.Langlands.Prism

open Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] (R : Prism L o)
  {ι : Type*} {x y : ι → L}

omit [Ranked L] in
lemma coarsens_duo (h : ∀ i, x i ≤ y i ∨ y i ≤ x i) :
    Coarsens (duo (⨆ i, x i) (⨆ i, y i)) (x ⊔ y) where
  left := (iSup_duo ..).trans iSup_sup_eq.symm
  right i := by
    rcases h i with hi | hi
    · exact ⟨false, (sup_eq_right.mpr hi).trans_le (le_iSup y i)⟩
    · exact ⟨true, (sup_eq_left.mpr hi).trans_le (le_iSup x i)⟩

variable {R}

lemma FiniteLoss.acute_mixed (hp : R.FiniteLoss (x ⊔ y)) (h : ∀ i, x i ≤ y i ∨ y i ≤ x i) :
    R.Acute (⨆ i, x i) (⨆ i, y i) :=
  (R.finiteLoss_duo ..).mp (hp.coarse (coarsens_duo h))

lemma FiniteLoss.overlap_mixed_eq (hp : R.FiniteLoss (x ⊔ y))
    (h : ∀ i, x i ≤ y i ∨ y i ≤ x i)
    {w : PosReal} (hw : R.deficit w (x ⊔ y) = R.loss (x ⊔ y)) :
    R.overlap w (⨆ i, x i) (⨆ i, y i) = R.excess (⨆ i, x i) (⨆ i, y i) := by
  refine le_antisymm ((hp.acute_mixed h).overlap_le w) ?_
  have ht := hp.tail_coarse_le (coarsens_duo h) w
  rwa [loss_duo, deficit_duo, hw, sub_self, sub_nonpos] at ht

/-- Parallel bumps. -/
lemma Proper.loss_parallel [Finite ι] [CutOK L]
    {i : ι} {x' y' : ι → L} (hp : R.Proper y')
    (hx : Bump i x x') (hy : Bump i y y')
    (h : x ≤ y) (hi : x i = y i) (hi' : x' i = y' i) :
    R.loss y' - R.loss y - (R.loss x' - R.loss x) =
      R.excess (⨆ j, y j) (⨆ j, x' j) := by
  have h' : x' ≤ y' := fun j => by
    by_cases hj : j = i
    · subst j; exact hi'.le
    rw [← hx.eq hj, ← hy.eq hj]
    exact h j
  rw [hp.loss_bump hy, (hp.mono h').loss_bump hx]
  have hi'' : (⨆ j, y j) ⊓ y' i ≤ ⨆ j, x j := by
    rw [hp.indep.meet_single hy.le, ← hi]
    exact le_iSup _ i
  rw [(hp.acute_bump hy).excess_split hi'' (iSup_mono h), ← hi', hx.join, add_sub_cancel_left]

lemma Proper.loss_mixed [Finite ι] [CutOK L] (hp : R.Proper (x ⊔ y))
    (h : ∀ i, x i ≤ y i ∨ y i ≤ x i) :
    R.loss (x ⊔ y) + R.loss (x ⊓ y) - R.loss x - R.loss y =
      R.excess (⨆ i, x i) (⨆ i, y i) := by
  cases nonempty_fintype ι
  have ha (i) : R.Acute (x i) (y i) := by
    rcases h i with hi|hi
    · exact R.acute_of_le hi
    exact (R.acute_of_le hi).symm
  rw [(hp.loss_uncross ha).2, Finset.sum_eq_zero, sub_zero]
  intro i _
  rcases h i with hi|hi
  · exact R.excess_of_le hi
  rw [R.excess_comm, R.excess_of_le hi]

end OAI.NumberTheory.Langlands.Prism

/-!
## Grouping addition loss

Regrouping independent pieces in fibers: the loss is the loss at the
coarse level plus the sum of losses at the fine level.
-/

namespace OAI.NumberTheory.Langlands.Prism

open Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] (R : Prism L o)
  {ι κ : Type*} {x : ι → L}

/-- Restrict family to a fiber. -/
def restrictTo {ι κ L : Type*} (p : ι → κ) (x : ι → L) (j : κ) (i : {i // p i = j}) : L := x i

/-- Join over a fiber. -/
def collect {ι κ L : Type*} [CompleteLattice L]
    (p : ι → κ) (x : ι → L) (j : κ) : L :=
  ⨆ i, restrictTo p x j i

omit [Ranked L] in
lemma coarsens_collect (p : ι → κ) (x : ι → L) :
    Coarsens (collect p x) x where
  left := iSup_fiberwise p x
  right i := ⟨p i, le_iSup (restrictTo p x (p i)) ⟨i, rfl⟩⟩

lemma deficit_collect_bound [Fintype κ] (p : ι → κ) (w : PosReal) (x : ι → L) :
    R.deficit w x ≤ R.deficit w (collect p x) + ∑ j, R.deficit w (restrictTo p x j) := by
  rw [← sub_le_iff_le_add', deficit, deficit, (coarsens_collect p x).1]
  rw [← mul_sub, sub_sub_sub_cancel_left]
  let S j := R.rect w (collect p x j)
  let T j := R.added w (restrictTo p x j)
  have hx : R.added w x = ⨆ j, T j :=
    (iSup_fiberwise p (fun i => R.rect w (x i))).symm
  rw [hx]
  have hsum (j) : w.val * gap (S j) (T j) = R.deficit w (restrictTo p x j) := by
    have hle : T j ≤ S j := R.added_le ..
    rw [gap, inf_eq_right.mpr hle]
    unfold S
    rw [rk_rect]
    rfl
  simp_rw [← hsum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((sub_rk_le_gap ..).trans (gap_iSup S T)) w.property.le

variable {R}

lemma finiteLoss_collected [Finite κ] (p : ι → κ)
    (h : R.FiniteLoss (collect p x)) (h' : ∀ j, R.FiniteLoss (restrictTo p x j)) :
    R.FiniteLoss x := by
  cases nonempty_fintype κ
  exact finiteLoss_of_bound fun w => (R.deficit_collect_bound p w x).trans
    (add_le_add (h.deficit_le w) (Finset.sum_le_sum fun j _ => (h' j).deficit_le w))

variable [Finite ι]

lemma Proper.collectProper (hx : R.Proper x) (p : ι → κ) : R.Proper (collect p x) :=
  ⟨hx.indep.fiberwise p, hx.finiteLoss.coarse (coarsens_collect p x)⟩

variable [CutOK L]

lemma Proper.restrict (hx : R.Proper x) (p : ι → κ) (j : κ) : R.Proper (restrictTo p x j) :=
  hx.comp Subtype.val_injective

theorem Proper.loss_collect [Fintype κ] (hx : R.Proper x) (p : ι → κ) :
    R.loss x = R.loss (collect p x) + ∑ j, R.loss (restrictTo p x j) := by
  refine Bump.walk (show ⊥ ≤ x from bot_le) (fun z =>
    R.loss z = R.loss (collect p z) + ∑ j, R.loss (restrictTo p z j)) ?_ ?_
  · have hc : collect p (⊥ : ι → L) = ⊥ := by
      ext j
      simp [collect, restrictTo]
    have hr : ∀ j, restrictTo p (⊥ : ι → L) j = ⊥ := fun _ => rfl
    simp [hc, hr]
  intro i u v _ hv hb _ _ _ ih
  have hp := hx.mono (hv.right bot_le)
  have he {j} (hj : j ≠ p i) : restrictTo p u j = restrictTo p v j := by
    funext k
    exact hb.eq (fun hk => hj (k.property.symm.trans (congrArg p hk)))
  have hr : Bump ⟨i, rfl⟩ (restrictTo p u (p i)) (restrictTo p v (p i)) :=
    ⟨fun k => hb.le k, fun hk => hb.eq (fun e => hk (Subtype.ext e))⟩
  have hc : Bump (p i) (collect p u) (collect p v) :=
    ⟨fun _ => iSup_mono fun k => hb.le k,
     fun hj => by rw [collect, collect, he hj]⟩
  have hc' : collect p u (p i) ⊔ v i = collect p v (p i) := hr.join
  have hs : ∑ j, R.loss (restrictTo p v j) - ∑ j, R.loss (restrictTo p u j) =
      R.excess (collect p u (p i)) (v i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem (p i) (Finset.mem_univ _)]
    · have := (hp.restrict p (p i)).loss_bump hr
      exact this
    · intro j _ hj
      rw [he hj, sub_self]
  have hm : (⨆ j, u j) ⊓ v i ≤ collect p u (p i) := by
    rw [hp.indep.meet_single hb.le]
    exact le_iSup (restrictTo p u (p i)) ⟨i, rfl⟩
  have hm' : collect p u (p i) ≤ ⨆ j, u j := by
    rw [← (coarsens_collect p u).1]
    exact le_iSup ..
  have huv := hp.loss_bump hb
  have hcol := (hp.collectProper p).loss_bump hc
  rw [(coarsens_collect p u).1] at hcol
  rw [(hp.acute_bump hb).excess_split hm hm', hc'] at huv
  linarith only [ih, hs, huv, hcol]

end OAI.NumberTheory.Langlands.Prism
