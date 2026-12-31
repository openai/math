module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Turn
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-!
# Rational padding & diagonal withdrawal for testing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}


/-- Raise total nominal width to an exact rational. -/
def Raised (y : Turn s l) (D : I → Tokens) : Prop :=
  ∃ q : ℚ, y.width ≤ q ∧ ∀ᶠ i in s.U.f, (D i).width l.col + (y.Y i).width l.col = q

/-- Eligible pad before the final stamp; `A` also to be avoided. -/
structure Permits (y : Turn s l) (A D : I → Tokens) : Prop where
  usage : Usage s.U s.K s.F (mixed I) D
  nonneg : ∀ᶠ i in s.U.f, 0 ≤ (D i).width
  apart : ∀ᶠ i in s.U.f, Disjoint (y.Y i) (D i)
  disjoint : ∀ᶠ i in s.U.f, Disjoint (A i) (D i)

/-- Annual pads in a particular allowance. -/
private structure AllowedPad (c : Col) (R D : Tokens) : Prop where
  sub : D ⊆ R
  fits : D.Fits {c}
  regular : D.Regular
  nonneg : 0 ≤ D.width

private theorem min_pad (c : Col) (R : Tokens) (f : Tokens → ℝ) :
    ∃ D, AllowedPad c R D ∧ ∀ E, AllowedPad c R E → f D ≤ f E := by
  classical
  let Z := R.powerset.filter (AllowedPad c R)
  have mem (D) : D ∈ Z ↔ AllowedPad c R D := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact and_iff_right_of_imp fun a => a.sub
  have ne : Z.Nonempty := by
    refine ⟨∅, (mem _).mpr ⟨Finset.empty_subset _, Tokens.fits_empty _, Tokens.regular_empty, ?_⟩⟩
    exact Tokens.width_empty.ge
  simpa only [mem] using Finset.exists_min_image Z f ne

private theorem approximate (y : Turn s l) (face : s.F = {l.col})
    {k} (h : Leading s.U s.K s.F k)
    {b j} (d : Drawer s.U s.K s.F k (mixed I) b j) {ε : ℝ} (he : 0 < ε) :
    ∃ D, Raised y D ∧ ∀ᶠ i in s.U.f,
      AllowedPad l.col ((k i).cell (b i) (j i)) (D i) ∧
      |((D i).width l.col : ℝ)| < ε := by
  obtain ⟨q,hq,u⟩ := exists_rat_btwn (lt_add_of_pos_right y.width he)
  let f (i) (c) := if c = l.col then q - (y.Y i).width c else 0
  have atCol (i) : f i l.col = q - (y.Y i).width l.col := ite_eq_left rfl
  have t : Tendsto (fun i => (f i l.col : ℝ)) s.U.f (𝓝 (q - y.width)) := by
    simp_rw [atCol,Rat.cast_sub]
    exact tendsto_const_nhds.sub y.limit
  have ev : ∀ᶠ i in s.U.f, 0 ≤ f i l.col ∧ |(f i l.col : ℝ)| < ε := by
    filter_upwards [t.eventually (Ioo_mem_nhds (sub_pos.mpr hq)
      (show (q : ℝ) - y.width < ε by linarith only [u]))] with i hi
    exact ⟨by exact_mod_cast hi.1.le, (abs_of_pos hi.1).trans_lt hi.2⟩
  have pos : ∀ᶠ i in s.U.f, 0 ≤ f i := by
    filter_upwards [ev] with i hi
    intro c
    by_cases g : c = l.col
    · subst c; exact hi.1
    · exact (ite_eq_right g).ge
  have wide : Wallet s.U s.F k f := by
    constructor
    · refine Eventually.of_forall fun i c hn => ite_eq_right fun e => hn ?_
      simpa [face] using e
    · filter_upwards [h.grid y.usage.valid, h.growing.eventually (Aligned.eventually_aligned q)]
        with i hi g
      intro c
      by_cases e : c = l.col
      · subst c; rw [atCol]; exact g.sub (hi _)
      · exact (show f i c = 0 from ite_eq_right e) ▸ Aligned.zero _
    · obtain ⟨N,hN⟩ := exists_nat_gt ε
      filter_upwards [ev,h.growing.eventually (eventually_ge_atTop N)] with i hi g
      intro c
      by_cases e : c = l.col
      · subst c
        have t' : (ε : ℝ) < (k i).n := hN.trans_le (by exact_mod_cast g)
        exact_mod_cast (hi.2.trans t').le
      · rw [show f i c = 0 from ite_eq_right e]
        positivity
  let D (i) := (k i).bar (b i) (j i) 0 (f i)
  obtain ⟨use,dw⟩ := d.bar (Wallet.const h.growing (s.F.supports_zero))
    wide (Eventually.of_forall fun _ => le_rfl) pos
  change Usage _ _ _ _ D at use
  change ∀ᶠ i in s.U.f, _ ∧ (D i).width = f i - 0 at dw
  refine ⟨D,⟨q,hq.le,?_⟩,?_⟩
  · filter_upwards [dw] with i hi
    rw [hi.2,sub_zero,atCol,sub_add_cancel]
  · filter_upwards [dw,use.fits,use.regular,pos,ev] with i hi fit reg hp eb
    refine ⟨⟨hi.1,face ▸ fit,reg,?_⟩,?_⟩
    · rw [hi.2,sub_zero]; exact hp
    · rw [hi.2,sub_zero]; exact eb.2

/--
Suppose pads making the new width rational always pass (cost tends to zero).
Find a passing pad of vanishing width. Diagonalize by minimizing in a drawer:
so the buffer for the annual words remains uniform, while we score for
small cost and small width.
-/
theorem withdraw (y : Turn s l) (face : s.F = {l.col}) (stock : WellStocked s.U s.K s.F)
    {A} (ha : Usage s.U s.K s.F (mixed I) A)
    (f : I → Tokens → ℝ)
    (pass : ∀ D, Permits y A D → Raised y D → Tendsto (fun i => f i (D i)) s.U.f (𝓝 0)) :
    ∃ D, Permits y A D ∧
      Tendsto (fun i => ((D i).width l.col : ℝ)) s.U.f (𝓝 0) ∧
      Tendsto (fun i => f i (D i)) s.U.f (𝓝 0) := by
  obtain ⟨k,h⟩ := stock.has_heading
  have both := y.usage.union ha
  obtain ⟨b,j,d,later⟩ := h.leading.fresh ManyRoles.univ.has both.spare.batchSpare both.valid
  let R i := (k i).cell (b i) (j i)
  have permits (D) (e : ∀ᶠ i in s.U.f, AllowedPad l.col (R i) (D i)) : Permits y A D := by
    refine ⟨d.usage (e.mono fun _ g => g.sub)
      (e.mono fun _ g => face.symm ▸ g.fits)
      (e.mono fun _ g => g.regular), e.mono fun _ g => g.nonneg, ?_, ?_⟩
    · filter_upwards [later,e] with i t g
      exact t.disjoint.mono Finset.subset_union_left g.sub
    · filter_upwards [later,e] with i t g
      exact t.disjoint.mono Finset.subset_union_right g.sub
  let fee (i) (D : Tokens) := max |(D.width l.col : ℝ)| |f i D|
  choose D good cheap using fun i => min_pad l.col (R i) (fee i)
  have bound (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in s.U.f, fee i (D i) < ε := by
    obtain ⟨E,raise,e⟩ := approximate y face h.leading d he
    have t := pass E (permits E (e.mono fun _ g => g.1)) raise
    filter_upwards [e,t.eventually (Metric.ball_mem_nhds 0 he)] with i g u
    refine (cheap i _ g.1).trans_lt (max_lt g.2 ?_)
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using u
  refine ⟨D, permits _ (Eventually.of_forall good),
    Metric.tendsto_nhds.mpr fun ε he => ?_, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  · filter_upwards [bound ε he] with i hi
    rw [Real.dist_eq, sub_zero]
    exact (le_max_left ..).trans_lt hi
  · filter_upwards [bound ε he] with i hi
    rw [Real.dist_eq, sub_zero]
    exact (le_max_right ..).trans_lt hi

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
