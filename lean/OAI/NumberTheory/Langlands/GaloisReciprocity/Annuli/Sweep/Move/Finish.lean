module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.Move

/-!
Finishing instead of merging.

At exit (fresh finish point), the rates computed on the finished board are
indeed the adjusted ones: changing the diagonal contact doesn't change the rate.
All loads decrease weakly; for the finisher, load decreases by at least the weighted
total contact drop. This provides enough penalty decay to match the negative cash
adjustment; the mesh size ensures validity of the linear estimate here.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {I : Type} [Fintype I] [Nonempty I]

namespace Move

variable {R : Campaign p K I} (M : Move R) {k d : I} {y : K}

def finish (y : K) : Board K I :=
  { M.b with
    x := M.pos y
    d := fun k d =>
      if k = M.i ∨ d = M.i then min M.l (M.b.d k d) else M.b.d k d }

lemma cut_left : (M.finish y).d M.i k = min M.l (M.b.d M.i k) :=
  ite_eq_left (Or.inl rfl)

lemma cut_right : (M.finish y).d k M.i = min M.l (M.b.d k M.i) :=
  ite_eq_left (Or.inr rfl)

lemma cut_other (hk : k ≠ M.i) (hd : d ≠ M.i) : (M.finish y).d k d = M.b.d k d :=
  ite_eq_right (not_or.mpr ⟨hk, hd⟩)

lemma cut_le : (M.finish y).d k d ≤ M.b.d k d := by
  change (if _ then _ else _) ≤ _
  split
  · exact min_le_right _ _
  exact le_rfl

lemma cut_here : (M.finish y).d M.i M.i = M.l := by
  rw [M.cut_left, M.a.waiting, min_eq_left M.a.ordered]

lemma cut_nn (hk : k ∈ M.b.s) (hd : d ∈ M.b.s) : 0 ≤ (M.finish y).d k d :=
  ite_nonneg (le_min M.a.lo (M.a.nn hk hd)) (M.a.nn hk hd)

lemma fin_x : (M.finish y).x M.i = y := ite_eq_left rfl

lemma fin_x_other (hk : k ≠ M.i) : (M.finish y).x k = M.b.x k := ite_eq_right hk

lemma finish_ready (h : M.Fresh y) : Ready R (M.finish y) M.j M.l M.t where
  top := M.a.top
  bottom := M.a.bottom
  ordered := M.a.ordered
  stage := M.a.stage
  unit hk := M.a.unit hk
  rational hk := M.a.rational hk
  mass := M.a.mass
  near {k} hk := by
    by_cases e : k = M.i
    · rw [e, M.cut_here, M.fin_x]
      exact h.1.deep.trans ((M.a.near M.a.live).mono (M.a.lower M.a.live))
    rw [M.fin_x_other e, M.cut_other e e]
    exact M.a.near hk
  sep {k d} hk hd ne := by
    by_cases e : k = M.i
    · subst k
      rw [M.cut_left, M.fin_x, M.fin_x_other ne.symm]
      exact h.2 _ hd ne.symm
    by_cases f : d = M.i
    · subst d
      rw [M.cut_right, M.a.symm hk hd, M.fin_x, M.fin_x_other e]
      exact (h.2 _ hk e).symm
    rw [M.cut_other e f, M.fin_x_other e, M.fin_x_other f]
    exact M.a.sep hk hd ne
  nn hk hd := M.cut_nn hk hd
  self {k} hk := by
    by_cases e : k = M.i
    · subst k
      exact Or.inl M.cut_here
    rw [M.cut_other e e]
    exact M.a.self hk
  max {k d} hk hd := by
    by_cases e : k = M.i
    · rw [e, M.cut_here, M.cut_left]
      exact min_le_left _ _
    rw [M.cut_other e e]
    exact M.cut_le.trans (M.a.max hk hd)
  cap hk v hv ht := le_trans (sum_le_sum fun _ hd => mul_le_mul_of_nonneg_right
    (min_le_min M.cut_le le_rfl) (M.a.pos hd).le) (M.a.cap hk v hv ht)

lemma finish_bound (h : M.Fresh y) : R.Bound (M.finish y) M.j M.w := by
  have no : M.i ∉ (M.finish y).wait M.t := by
    intro hi
    exact M.a.strict_lt.ne (M.cut_here.symm.trans (mem_filter.mp hi).2)
  refine M.next _ (M.finish_ready h) (M.a.reduce no ?_)
  intro k hk
  have ne : k ≠ M.i := by rintro rfl; exact no hk
  obtain ⟨h1, h2⟩ := mem_filter.mp hk
  rw [M.cut_other ne ne] at h2
  exact mem_filter.mpr ⟨h1, h2⟩

lemma cut_load_le : (M.finish y).load k ≤ M.b.load k :=
  sum_le_sum fun _ hd => mul_le_mul_of_nonneg_right M.cut_le (M.a.pos hd).le

lemma cut_load_diff :
    (M.finish y).load k - M.b.load k =
      ∑ d ∈ M.b.s, ((M.finish y).d k d - M.b.d k d) * M.b.m d := by
  simp_rw [sub_mul]
  rw [sum_sub_distrib]
  rfl

lemma cut_load_i :
    (M.finish y).load M.i - M.b.load M.i =
      (M.l - M.t) * M.b.m M.i + M.extra M.exit := by
  rw [M.cut_load_diff, ← add_sum_erase _ _ M.a.live,
    M.cut_here, M.a.waiting]
  refine congrArg (_ + ·) (sum_congr rfl fun d hd => ?_)
  obtain ⟨ne, h⟩ := mem_erase.mp hd
  rw [M.cut_left, M.exit_d h ne, add_sub_cancel_left]

lemma cut_load_other (hk : k ∈ M.b.s) (ne : k ≠ M.i) :
    (M.finish y).load k - M.b.load k = M.exit k * M.b.m M.i := by
  rw [M.cut_load_diff, sum_eq_single_of_mem _ M.a.live, M.cut_right,
    M.a.symm hk M.a.live, M.exit_d hk ne, add_sub_cancel_left]
  exact fun d _ hd => by rw [M.cut_other ne hd, sub_self, zero_mul]

lemma exit_rate (y : K) (hk : k ∈ M.b.s) :
    M.rate M.exit k = R.rate (M.finish y) M.j k := by
  rw [rate, Campaign.rate, Campaign.rate, show (M.finish y).m = M.b.m from rfl]
  split
  next h =>
    subst k
    rw [M.a.waiting, M.cut_here,
      sub_eq_iff_eq_add.mp M.cut_load_i, sub_add_eq_sub_sub, sub_add_eq_sub_sub]
    simp only [sub_div, mul_div_cancel_right₀ _ (M.a.pos hk).ne']
    ring
  next h =>
    rw [M.cut_other h h, sub_eq_iff_eq_add.mp (M.cut_load_other hk h)]
    ring

lemma exit_cash_bound : -(32 * M.extra M.exit) ≤ R.g := by
  suffices lo : (M.l - M.t) * Fintype.card I ≤ M.extra M.exit by
    linarith only [lo, M.a.short]
  rw [← M.a.mass, ← add_sum_erase _ _ M.a.live, mul_add, mul_sum]
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr M.a.ordered)
    (M.a.pos M.a.live).le)).trans (sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
      (M.exit_ge d) (M.a.pos (mem_of_mem_erase hd)).le)

private lemma exp_le {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 0) :
    Real.exp x ≤ 1 + x / 2 := by
  rw [← mul_le_mul_iff_right₀ (Real.exp_pos (-x)),
    ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (by linarith))
  linarith only [mul_nonpos_of_nonpos_of_nonneg hi (show 0 ≤ x + 1 by linarith)]

lemma finish_decay :
    R.weight ((M.finish y).load M.i) ≤ M.W * (1 + 14 * M.extra M.exit / R.g) := by
  have h : (M.finish y).load M.i ≤ M.b.load M.i + M.extra M.exit := by
    rw [sub_eq_iff_eq_add.mp M.cut_load_i]
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr M.a.ordered)
      (M.a.pos M.a.live).le
    linarith only [this]
  refine (R.weight_mono h).trans ?_
  rw [Campaign.weight, mul_add 32, add_div, Real.exp_add, ← mul_assoc, ← Campaign.weight, ← W]
  apply mul_le_mul_of_nonneg_left _ M.Wnn
  have lo : -1 ≤ 32 * M.extra M.exit / R.g := by
    rw [le_div_iff₀ R.gpos]
    linarith only [M.exit_cash_bound]
  have hi := div_nonpos_of_nonpos_of_nonneg M.exit_extra R.gpos.le
  rw [mul_div_assoc] at lo
  rw [mul_div_assoc, mul_div_assoc]
  exact (exp_le lo (by linarith only [hi])).trans (by linarith only [hi])

lemma finish_penalty :
    R.penalty (M.finish y) - R.penalty M.b ≤ M.cash M.exit := by
  rw [Campaign.penalty, Campaign.penalty, show (M.finish y).s = M.b.s from rfl,
    show (M.finish y).m = M.b.m from rfl, ← sum_sub_distrib, ← add_sum_erase _ _ M.a.live]
  refine (add_le_of_nonpos_right (sum_nonpos fun d hd => sub_nonpos.mpr
    (mul_le_mul_of_nonneg_right (R.weight_mono M.cut_load_le)
      (pow_nonneg (M.a.pos (mem_of_mem_erase hd)).le _)))).trans ?_
  rw [sub_le_iff_le_add, cash, ← W]
  exact (mul_le_mul_of_nonneg_right M.finish_decay
    (pow_nonneg (M.a.pos M.a.live).le _)).trans (le_of_eq (by ring))

lemma fresh_good (h : M.Fresh y) : M.Good M.exit y := by
  constructor
  · intro k hk
    rw [M.exit_rate y hk]
    exact (M.finish_ready h).strict hk
  have e : M.cost M.exit y = R.cost (M.finish y) M.j :=
    congrArg _ (orders_congr (fun _ _ => rfl) (fun _ => M.exit_rate y))
  rw [e, add_assoc]
  exact (M.finish_bound h).trans
    (add_le_add le_rfl (sub_le_iff_le_add'.mp M.finish_penalty))

end Move

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep
