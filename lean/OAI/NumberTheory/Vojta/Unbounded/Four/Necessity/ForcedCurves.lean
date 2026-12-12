module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Necessity.ExcessStatement
public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightProperties
public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.ClassificationStatement
import OAI.NumberTheory.Vojta.Unbounded.Four.Necessity.UnboundedExcess
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.OrderTheory
import OAI.NumberTheory.Vojta.Unbounded.Four.MarkCount

/-!
# Necessity for the two low genera

Constructs the common setup in each case, then concludes via
`Setup.excess` from Estimate.

## Guide

We follow Main (roughly lines 5350–5415) with a few changes, notably
dyadic constructions in both cases. Notation below:

* points = places on the function field F over K
* M = line divisor for tuple f, degree m
* R = set of marks (where coordinate orders differ), cardinality r
* h(D) = height function on points associated to divisor D
* arithmetic arguments on a sequence or away from finitely many points,
  so exceptional evaluation issues (poles etc.) don't affect them

We construct data (`Setup`) providing:

* An origin O. "Opposition" j on points such that every
  [P]+[jP]−2[O] is principal.
* A sequence of points approaching O to high order at 2. More precisely,
  the log absolute value of a function x grows at least linearly
  (≥ n log 2) simultaneously for all dyadic places. x has poles at
  most 2[O] and is j-invariant.
* A j-invariant function t, whose value on our points has bounded radical.
  Its zeros and poles "cover" some marks. S lists the marks still to cover,
  with c card(S) ≤ m. O ∈ S if S nonempty.
* Coordinates (field generators) of the points and their opposites all
  in one fixed number field.

In genus zero (`rational_setup`), pick t such that t=∞,0 at two chosen marks
(pad if needed); do this easily by Riemann-Roch in degree zero. Then
card(S) = max(r−2, 0). Arrange t(O)=1; take x=1/(t−1). j is trivial.
Use t-values 9^(2^n), so our sequence has high contact as desired. This
is like the 4^(3^n) in Main.

In genus one (`elliptic_setup`), take t=1; S=R. Use `Classification` for
Weierstrass coordinates x,y with O at infinity and involution (j) on the
function field giving the required principal divisors. Start with a point
with x sufficiently large dyadically and repeatedly apply the duplication
formula; direct valuation calculations give the growth without needing
torsion or reduction results. See `Dyadic` for this and the genus zero
construction.

The unbounded excess now follows uniformly (`Estimate`).

* For each divisor H, h(H)(P) + h(H)(jP) =
  deg(H) h(2[O])(P) + O(1) by functoriality and the principal-divisor
  relations; this is our form of Main's opposite-heights equality
  (no need for canonical heights).
* Put D = reduced(S), D' = reduced(S ∪ {O}). Then
  deg(M) ≥ (c−1) deg(D) + deg(D') by a case split on S empty,
  using m ≥ 1 if empty.
  As h(2[O]) ≥ 0, it follows we can select a sign (point or opposite)
  at each n such that on these points
  h(M) ≥ (c−1) h(D) + h(D') − O(1).
* Even after selecting signs, we have a generic sequence, by the
  dyadic growth of x.
  For all our evaluations (of any finite collection of functions),
  we can use a fixed number field, enlarging it as needed by the height
  machine. When we use its estimates we do this and work over **one**
  such field.
* By radical comparison, on our sequence:
    rad(f) ≤ h(D) + O(1)
    rad(f) ≤ h(D') − (n log 2)/2 + O(1)
  Indeed we can bound the "covered" marks' cost by the bounded rad(1:t).
  In the second inequality D' has O (even if S empty!), allowing the
  saving from truncation there: see `HeightMachine.rad_compare_save`,
  applied with x.
* Using these with multipliers c−1 and 1 gives
  c rad(f) ≤ h(M) − (n log 2)/2 + O(1),
  while the projective tuple height is h(M)+O(1).
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace Necessity
open Finsupp (single)
open LowGenus
open scoped IntermediateField
open Classical

-- Rational curves

private lemma pick_two {α : Type} [Infinite α] (s : Finset α) :
    ∃ (A B O : α) (S : Finset α),
      A ≠ B ∧ O ≠ A ∧ O ≠ B ∧
      (S.Nonempty → O ∈ S) ∧ s ⊆ insert A (insert B S) ∧ S.card = s.card - 2 := by
  obtain ⟨t, hst, ht⟩ := Infinite.exists_superset_card_eq s (max s.card 2) (le_max_left ..)
  obtain ⟨A, u, hA, rfl, hu⟩ := Finset.card_eq_succ.mp
    (show t.card = s.card - 2 + 1 + 1 by omega)
  obtain ⟨B, S, hB, rfl, hS⟩ := Finset.card_eq_succ.mp hu
  simp at hA
  by_cases h : S.Nonempty
  · obtain ⟨O, hO⟩ := h
    exact ⟨A, B, O, S, hA.1, ne_of_mem_of_not_mem hO hA.2,
      ne_of_mem_of_not_mem hO hB, fun _ => hO, hst, hS⟩
  · obtain ⟨O, hO⟩ := Infinite.exists_notMem_finset {A, B}
    simp at hO
    exact ⟨A, B, O, S, hA.1, hO.1, hO.2, fun h' => (h h').elim, hst, hS⟩

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FunctionFieldTheory]

private lemma principal (hg : genus F = 0) (D : Divisor F) (h : deg D = 0) :
    ∃ z, divs z = D := by
  obtain ⟨z, -, hz⟩ := exists_effective (D := -D) (by simp [hg, h])
  exact ⟨z, (eq_of_le_of_deg_eq (sub_nonneg.mp hz) (by simp [h])).symm⟩

private lemma coordinate (hg : genus F = 0) {A B O : Place F}
    (h : A ≠ B) (ha : O ≠ A) (hb : O ≠ B) :
    ∃ t : F, fdeg t = 1 ∧ A ∈ marks ![1, t] ∧ B ∈ marks ![1, t] ∧
      poles ((t - 1)⁻¹) ≤ single O 2 := by
  obtain ⟨z, hz⟩ := principal hg (single B 1 - single A 1) (by simp)
  have za : A.ord z = -1 := by
    rw [← divs_apply, hz]
    simp [h]
  have zb : B.ord z = 1 := by
    rw [← divs_apply, hz]
    simp [h.symm]
  have zo : O.ord z = 0 := by
    rw [← divs_apply, hz]
    simp [ha, hb]
  have hres : O.res z ≠ 0 := O.res_ne_zero_iff.mpr
    ⟨A.ne_zero_of_ord_ne (by simp [za]), zo⟩
  have hzp : poles z = single A 1 := by
    refine le_antisymm ((poles_le_iff (by simp)).mpr ?_)
      ((single_le_divisor (poles_nonneg z)).mpr ?_)
    · rw [hz, neg_sub]
      simp
    · simp [poles_apply, za]
  -- Scale so t(O) = 1
  let t := algebraMap K F (O.res z)⁻¹ * z
  have ht : poles t = single A 1 := (poles_C_mul (inv_ne_zero hres) z).trans hzp
  have hd : fdeg t = 1 := by simp [fdeg, ht]
  refine ⟨t, hd, ⟨1, 0, ?_⟩, ⟨1, 0, ?_⟩, ?_⟩
  · change A.ord t ≠ A.ord 1
    simp only [t, Place.ord_C_mul _ (inv_ne_zero hres), za, Place.ord_one]
    decide
  · change B.ord t ≠ B.ord 1
    simp only [t, Place.ord_C_mul _ (inv_ne_zero hres), zb, Place.ord_one]
    decide
  have res : O.res t = 1 := by
    unfold t
    rw [O.res_mul (O.reg_algebraMap _) zo.ge,
      O.res_algebraMap, inv_mul_cancel₀ hres]
  -- The function x=1/(t−1) thus has its unique pole at O.
  rw [← map_one (algebraMap K F)]
  have hnc := fdeg_pos_iff.mp (show 0 < fdeg t by rw [hd]; decide)
  have v : O.value t = some 1 := O.value_eq_some_iff.mpr
    ⟨O.reg_of_res_ne (by rw [res]; exact one_ne_zero), res⟩
  change fiberDiv t (some 1) ≤ _
  have hp : single O 1 ≤ fiberDiv t (some 1) :=
    (single_le_divisor (fiberDiv_nonneg _ _)).mpr (Int.add_one_le_iff.mpr (hnc.fiberDiv_pos.mpr v))
  rw [← eq_of_le_of_deg_eq hp (by simp [deg_fiberDiv, hd])]
  simp

variable {f : Fin 4 → F} {c : ℝ} (s : Finset (Place F))

private lemma rational_setup (hg : genus F = 0) (hs : marks f ⊆ s)
    (hm : 0 < deg (lineDiv f)) (hle : c * (s.card - 2 : ℝ) ≤ deg (lineDiv f)) :
    Nonempty (Setup f c) := by
  obtain ⟨A, B, O, S, h, ha, hb, hO, hS, card⟩ := pick_two s
  obtain ⟨t, hd, hA, hB, hp⟩ := coordinate hg h ha hb
  have hnc : Nonconstant t := fdeg_pos_iff.mp (by rw [hd]; decide)
  choose P hP using fun n : ℕ => hnc.exists_value (some (9 ^ (2 ^ n)))
  simp only [Place.value_eq_some_iff] at hP
  exact ⟨{
    O
    t
    t_ne := hnc.ne_zero
    x := (t - 1)⁻¹
    poles_x := hp
    S
    origin := hO
    cover := by
      intro Q hQ
      have hmem := hS (hs hQ)
      simp only [Finset.mem_insert] at hmem
      rcases hmem with rfl | rfl | hmem
      · exact .inl hA
      · exact .inl hB
      · exact .inr hmem
    cost := by
      rw [card]
      rcases le_total 2 s.card with hh | hh
      · simpa only [Nat.cast_sub hh, Nat.cast_ofNat] using hle
      · simpa only [Nat.sub_eq_zero_of_le hh, Nat.cast_zero, mul_zero] using
          (show (0 : ℝ) ≤ deg (lineDiv f) by exact_mod_cast hm.le)
    j := Equiv.refl _
    σ := AlgEquiv.refl
    σt := rfl
    σx := rfl
    ord_j _ _ := rfl
    res_j _ _ := rfl
    pair Q := principal hg _ (by simp)
    P
    a := 9
    power n := by simpa using (hP n).2
    fast := by
      have eq (n) : (P n).res ((t - 1)⁻¹) = (9 ^ (2 ^ n) - 1)⁻¹ := by
        rw [Place.res_inv, (P n).res_sub (hP n).1 (P n).reg_one, Place.res_one, (hP n).2]
      simp_rw [eq]
      exact rational
    fixed := by
      refine ⟨⊥, inferInstance, {t}, (fdeg_eq_one_iff hnc).mp hd, ?_⟩
      rintro n _ rfl
      apply and_self_iff.mpr
      rw [(hP n).2]
      exact pow_mem (ofNat_mem _ 9) _
  }⟩

-- Elliptic curves

private lemma elliptic_setup [Classification] (hg : genus F = 1) (hs : marks f ⊆ s)
    (hle : c * s.card ≤ deg (lineDiv f)) :
    Nonempty (Setup f c) := by
  obtain ⟨O, hO⟩ : ∃ O, s.Nonempty → O ∈ s := by
    by_cases h : s.Nonempty
    · obtain ⟨O, h⟩ := h
      exact ⟨O, fun _ => h⟩
    · exact ⟨Classical.ofNonempty, fun h' => (h h').elim⟩
  obtain ⟨d⟩ := Classification.cubic hg O
  let j := placeEquiv d.σ
  have hj : j O = O := by
    have h : poles d.x (j O) = poles d.x O := by simp [j, poles_apply, d.σx]
    rw [d.poles_x, Finsupp.single_eq_same] at h
    by_contra hn
    simp [hn] at h
  obtain ⟨X, Y, heq, fast, E, _, hXY⟩ := elliptic d.a d.b
  choose P _ px py using fun n => d.lift (X n) (Y n) (heq n)
  exact ⟨{
    O
    t := 1
    t_ne := one_ne_zero
    x := d.x
    poles_x := d.poles_x.le
    S := s
    origin := hO
    cover := hs.trans Set.subset_union_right
    cost := hle
    j
    σ := d.σ
    σt := map_one _
    σx := d.σx
    ord_j := placeEquiv_ord d.σ
    res_j := placeEquiv_res d.σ
    pair Q := by
      by_cases h : Q = O
      · refine ⟨1, ?_⟩
        rw [h, hj, divs_one, ← Finsupp.single_add]
        norm_num
      · exact ⟨_, d.div_x Q (j Q) h (placeEquiv_ord d.σ Q)⟩
    P
    a := 1
    power _ := by simp
    fast := by simp_rw [px]; exact fast
    fixed := by
      refine ⟨E, inferInstance, _, d.generate, ?_⟩
      rintro n _ (rfl | rfl)
      · simpa only [j, placeEquiv_res, d.σx, px, and_self] using (hXY n).1
      · unfold j
        rw [placeEquiv_res, d.σy, Place.res_neg, py]
        exact ⟨(hXY n).2, E.neg_mem (hXY n).2⟩
  }⟩

private lemma setup [Classification] (hs : marks f ⊆ s) (hm : 0 < deg (lineDiv f))
    (hg : genus F ≤ 1)
    (hle : c * (2 * genus F - 2 + s.card : ℝ) ≤ deg (lineDiv f)) :
    Nonempty (Setup f c) := by
  rcases show genus F = 0 ∨ genus F = 1 by omega with h | h <;> rw [h] at hle
  · apply rational_setup s h hs hm
    linear_combination hle
  · apply elliptic_setup s h hs
    linear_combination hle

end Necessity

public theorem necessity [FunctionFieldTheory] [HeightMachine] [LowGenus.Classification] : Necessity := by
  intro F _ _ _ f hf hm c hc hg hle
  have hs := marks_finite f
  rw [Set.ncard_eq_toFinset_card _ hs] at hle
  obtain ⟨w⟩ := Necessity.setup hs.toFinset (by simp) hm hg hle
  exact w.excess hc hf hm

end OAI.NumberTheory.Vojta.Unbounded.Four
