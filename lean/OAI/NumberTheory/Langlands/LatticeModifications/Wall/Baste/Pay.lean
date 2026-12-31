module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Baste
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean.Redeems.Redeem
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Canvas.Votes
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Paid knots vote, targeting tax on through-depth
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Baste
open Insertion Filter

variable {I : Type} [Fintype I] [LinearOrder I]
    {Z Atom : Type*} [Fintype Atom]
    {w : Bean Z Unit I} {a : Baste I} {k : a.knot}
    {s : I → ℝ} {χ : Atom → ℝ} {K η E P g c : ℝ}

structure Strong (w : Bean Z Unit I) (s : I → ℝ) (χ : Atom → ℝ)
    (K η E P g : ℝ) : Prop where
  law : w.Law
  positive (x) : 0 < χ x
  kit : 0 < K
  ratio : 0 < η
  amp : 0 < E
  big : w.K ^ 2 ≤ K * E
  pay : η * (K * E) ≤ P
  cheap (x) : K * w.K ≤ χ x * E
  wins {i j} : i < j → 1 ≤ (s i - s j) * E
  spread (i j) : 2 * (1 + (s i - s j) * E) ≤ g

lemma strong (hw : w.Law) (hs : StrictAnti s) (hp : ∀ x, 0 < χ x)
    (hK : 0 < K) (hη : 0 < η) :
    ∃ E, ∃ P > w.K ^ 2, ∃ g, Strong w s χ K η E P g := by
  have one (x : ℝ) {y} (hy : 0 < y) : ∀ᶠ e in atTop, x ≤ y * e := by
    filter_upwards [eventually_ge_atTop (x/y)] with z hz
    exact (div_le_iff₀' hy).mp hz
  have cheap : ∀ᶠ e in atTop, ∀ x, K * w.K ≤ χ x * e :=
    eventually_all.mpr fun x => one _ (hp x)
  have wins : ∀ᶠ e in atTop, ∀ i j, i < j → 1 ≤ (s i - s j) * e := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · simpa [h] using one 1 (sub_pos.mpr (hs h))
    · simp [h]
  obtain ⟨e,he,big,ch,wi⟩ := ((eventually_gt_atTop 0).and ((one (w.K ^ 2) hK).and
    (cheap.and wins))).exists
  obtain ⟨P,hP,py⟩ := ((eventually_gt_atTop (w.K ^ 2)).and
    (eventually_ge_atTop (η * (K * e)))).exists
  obtain ⟨g,hg⟩ := (eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_ge_atTop (2 * (1 + (s i - s j) * e))).exists
  exact ⟨e,P,hP,g,hw,hp,hK,hη,he,big,py,ch,fun {_ _} => wi _ _,hg⟩

def tax (a : Baste I) (E : ℝ) (i : I) := E * a.c.T () i

def rate (a : Baste I) (s : I → ℝ) (E : ℝ) : Canvas.Rate Unit I :=
  ⟨1, 0, fun _ i j => a.tax E i * (s i - s j)⟩

def plus (a : Baste I) (s : I → ℝ) (E : ℝ) (k : a.knot) :=
  a.c.balance (a.rate s E) k

variable (h : Strong w s χ K η E P g) (ha : a.Sound w g) (tr : a.Trial w P c)

include ha in
lemma dose (k : a.knot) : ∑ _ ∈ k.paid, a.c.σ ≤ 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, ha.σ_eq, ← div_eq_mul_inv,
    div_le_one (by exact_mod_cast (Fintype.card_pos (α := a.J)))]
  exact_mod_cast Finset.card_le_univ _

include ha in
lemma plus_nn (k : a.knot) (s E) : 0 ≤ a.plus s E k := by
  apply sub_nonneg.mpr
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (dose ha k)
  simp only [Canvas.coupon, rate, Pi.zero_apply, zero_add]
  refine (sub_le_self _ (mul_nonneg ha.small.step_nonneg (Nat.cast_nonneg _))).trans ?_
  exact mul_le_of_le_one_right ha.small.sigma.le (ha.upper _)

include h ha tr
omit [Fintype Atom] in
lemma Strong.fits : a.c.Fits (a.rate s E) where
  equal _ _ := by simp [rate]
  early _ i {j} ij := by
    simp only [rate,tax]
    convert le_mul_of_one_le_right (tr.hier.pos () i).le (h.wins ij) using 1
    all_goals first | rfl | ring
  late _ i {j} ji := by
    simp only [rate,tax]
    have := (mul_le_mul_of_nonneg_right (h.spread j i)
      (tr.hier.pos () i).le).trans (ha.spread_le ji)
    linarith only [this]
  balance k := plus_nn ha k s E


structure Gem (I Atom : Type*) where
  idx : I
  unit : Atom → ℝ

structure Jewel
    (test : I → (Atom → ℝ) → ℝ → Prop)
    (K c tax : ℝ) (r : Gem I Atom) : Prop where
  nice (x) : 0 ≤ r.unit x
  cheap (x) : K * r.unit x ≤ tax
  through : ∃ d ≥ K * tax * c, test r.idx (c • r.unit) d

def bid (a : Baste I) (s : I → ℝ) (χ : Atom → ℝ) (E : ℝ)
    (i : I) (r : Gem I Atom) :=
  a.c.σ * ((∑ x, χ x * r.unit x) + a.tax E i * (s i - s r.idx))

variable {z : Z} {test : I → (Atom → ℝ) → ℝ → Prop}
    (ht : w.Redeems (fun _ => χ) η z test)
include ht

private lemma parcel {i n}
    (hn : a.c.MayUse w.F w.K (y w c z) (w.ready a.c.T P c z) i n) :
    ∃ r : Gem I Atom, r.idx = w.F.idx n ∧ Jewel test K c (a.tax E i) r ∧
      a.bid s χ E i r = a.c.wage (a.rate s E) 0 (y w c z) i (w.F.idx n) := by
  obtain ⟨d, _,hd,_,f,hf,xf,done⟩ := ht.deliver h.ratio h.law tr h.big h.pay
    (between w tr.money z) n i hn.here hn.range hn.small
  let r : Gem I Atom := ⟨w.F.idx n, fun x => f x / c⟩
  have nice (x) : 0 ≤ r.unit x := div_nonneg (hf x) tr.money.le

  have cost : (∑ x, χ x * r.unit x) = y w c z () (w.F.idx n) := by
    simp [r,y,xf,Finset.sum_div,mul_div_assoc]
  refine ⟨r,rfl,⟨nice, ?_, d, ?_, ?_⟩, ?_⟩
  · intro x
    have lo : χ x * r.unit x ≤ w.K * a.c.T () i := by
      refine (Finset.single_le_sum (f := fun y => χ y * r.unit y)
        (fun y _ => mul_nonneg (h.positive y).le (nice y)) (Finset.mem_univ x)).trans ?_
      rw [cost]
      rcases hn.small with ⟨⟨⟩,small⟩
      have d := (tr.hier.pos () (w.F.idx n)).le
      rcases lt_trichotomy i (w.F.idx n) with il|eq|il
      · refine (small ()).trans (mul_le_mul_of_nonneg_left ?_ tr.K_pos.le)
        linarith only [d,tr.hier.drop () il]
      · subst i; exact small ()
      · rw [(hn.last il).2]
        exact mul_nonneg tr.K_pos.le (tr.hier.pos ..).le
    apply le_of_mul_le_mul_left _ (h.positive x)
    unfold tax
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left lo h.kit.le).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.cheap x) (tr.hier.pos ..).le
  · simpa [tax,mul_assoc] using hd ()
  · have : c • r.unit = f := by
      ext x
      exact mul_div_cancel₀ _ tr.money.ne'
    rw [this]
    exact done
  · rw [bid,cost]
    simp [r,Canvas.wage,rate,ha.label]


variable [Nonempty I]

private lemma port (hit : a.Hit w c z) {j} (hj : j ∈ k.paid) :
    ∃ r : Gem I Atom,
      Jewel test K c (a.tax E (k.vote j)) r ∧
      let l := (a.grid w c z).bid j + a.c.coupon (a.rate s E) j (k.vote j)
      let b := a.bid s χ E (k.vote j) r
      l ≤ b ∧ (k.colors = (a.grid w c z).close a.c.τ → r.idx = k.vote j ∧ l = b) := by
  have hx := ha.test h.law tr z
  obtain ⟨n,here,reach,small,target,last⟩ := hx.for_meter hit (k.vote j)
  have use : a.c.MayUse _ _ _ _ _ _ :=
    ⟨here,fun h => reach (le_of_not_gt h),small,last⟩
  obtain ⟨r,e,nice,earn⟩ := parcel h ha tr ht use
  let fit := h.fits ha tr
  dsimp only
  refine ⟨r,nice,?_, fun eq => ?_⟩
  · rw [earn, ← le_sub_iff_add_le]
    apply fit.fair hx
    rw [ha.label]
    exact use
  · have on := target j () (by
      rw [← ha.label, Equiv.symm_apply_apply]
      change _ ∈ (a.grid w c z).close a.c.τ j
      rw [← eq]
      exact (k.chamber.nonempty j).choose_spec)
    refine ⟨e.trans on,?_⟩
    have onto : w.F.idx n = (a.c.label (k.vote j)).2 := by rw [ha.label]; exact on
    rw [earn, ← eq_sub_iff_add_eq, onto, fit.at_target]
    exact (Knot.vote_wins ha.small.tau eq hj).symm


lemma Strong.portfolio (hit : a.Hit w c z) (k : a.knot) :
    ∃ r : k.paid → Gem I Atom,
      (∀ j : k.paid, Jewel test K c (a.tax E (k.vote j)) (r j)) ∧
      let due := ∑ j ∈ k.paid, (a.grid w c z).bid j
      let wage := a.plus s E k + ∑ j : k.paid, a.bid s χ E (k.vote j) (r j)
      1 + due ≤ wage ∧
      (k.colors = (a.grid w c z).close a.c.τ →
        (∀ j : k.paid, (r j).idx = k.vote j) ∧ wage = 1 + due) := by
  choose r nice lo eq using fun j : k.paid => port h ha tr ht hit j.prop
  refine ⟨r,nice,?_, fun hc => ⟨fun j => (eq j hc).1, ?_⟩⟩
  · conv_rhs =>
      rw [plus, Canvas.balance, ← Finset.sum_attach]
    conv_lhs => rw [← Finset.sum_attach]
    unfold rate
    rw [sub_add_eq_add_sub, add_sub_assoc, add_le_add_iff_left,
      le_sub_iff_add_le, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => lo j
  · symm
    conv_rhs =>
      rw [plus, Canvas.balance, ← Finset.sum_attach]
    conv_lhs => rw [← Finset.sum_attach]
    unfold rate
    rw [sub_add_eq_add_sub, add_sub_assoc, add_right_inj,
      eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (eq j hc).2

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Baste
