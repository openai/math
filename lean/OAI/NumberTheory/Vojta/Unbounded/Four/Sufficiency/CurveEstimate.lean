module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimateStatement
public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightProperties
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Divisor
import OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CompositumCost
import OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.MarkedTriple
import OAI.NumberTheory.Vojta.Unbounded.Four.RadicalExtension
import OAI.NumberTheory.Vojta.Unbounded.RamificationMean

/-!
# Curve sufficiency proof for Theorem C

Here we prove `Sufficiency` from `Triple` (absolute triple abc over number fields
inside K), using the function-field and height theories of this project.
As in Main lines 5253–5348, following the Belyi map method [Bel79, Elk91,
vF07] (see Main for references). Just the applications needed here, not
the general statements for surfaces or heights of arbitrary divisors. We
combine the comparisons to avoid working with the canonical divisor
itself. We use the field cost of the main statement throughout.

Notation for the proof:

* x is the tuple to be estimated; z specifies the markings (might be x
  itself); r is the number of markings. We assume
  `deg(lineDiv x) < c (2g - 2 + r)`. We estimate h(x(P)) over all
  points P, using the radical of z(P). Here x(P) means the tuple of residues
  and likewise for z etc. We work first off a finite set of points
  (`curve_eventually`).
* Choose an abc triple t and an extra marking divisor V as in
  `Sufficiency.MarkedTriple`. We have `deg(lineDiv t) - deg V ≥ 2g - 2 + r`. Thus
  the divisor
  `c (α lineDiv t - V) - lineDiv x`
  has positive degree, where α is slightly less than 1 (corresponds to
  1-ρ in Main). The associated height is bounded below; we obtain
  `h(x(P)) ≤ c (α h(t(P)) - hV(P)) + O(1)`. See `compare`.
* Suppose x(P) and z(P) have entries in E. To contain t(P) and the
  auxiliary evaluations needed to compare radicals, we pass to L = E k
  with a *fixed* number field k; here we use that x generates the
  function field. Apply triple abc there with cost parameter u/2, and
  compare costs upon extension by `Sufficiency.CompositumCost`:
  `α h(t(P)) ≤ rad L t(P) + O(cost u E)`.
* For the radicals we have
  `rad L t(P) ≤ rad E z(P) + hV(P) + O(1)`
  since t marks only points in marks(z) and Supp(V), and radical can only
  decrease under field extension. Thus we can cancel V in the estimate.
  See `rad_compare` in `CurveHeight.HeightProperties` for the comparison, and `rad_anti`.
* Then include the finite set too (`curve_estimate`).
* Apply this in `suff`: if genus ≥ 2, take z constant with one entry
  and replace c to ensure the strict degree inequality; this case gives
  the bound purely in terms of field cost. Otherwise when the strict
  degree inequality holds with z=x, apply directly.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Filter

open scoped Topology in
private theorem shrink {m c d e : ℝ} (h : m < c * (d - e)) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ m < c * (α * d - e) := by
  have cont : Continuous (fun α : ℝ => c * (α * d - e)) := by fun_prop
  have H : ∀ᶠ α : ℝ in 𝓝[<] 1, m < c * (α * d - e) :=
    cont.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa))
  obtain ⟨α, ha, h0, h1⟩ := (H.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one))).exists
  exact ⟨α, h0, h1, ha⟩

private theorem triple_form (H : Triple) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {u : ℝ} (hu : 0 < u) :
    ∃ B : ℝ, ∀ (E : Num) [NumberField E] (t : Fin 3 → K),
      (∀ i, t i ∈ E) → (∀ i, t i ≠ 0) → ∑ i, t i = 0 →
      α * hgt t ≤ rad E t + B * cost u E := by
  obtain ⟨C, hC⟩ := H α⁻¹ ((one_lt_inv₀ h0).mpr h1) u hu
  refine ⟨α * C, ?_⟩
  intro E _ t hmem ht hs
  apply (mul_le_mul_of_nonneg_left (hC E t hmem ht hs) h0.le).trans
  rw [mul_add, mul_inv_cancel_left₀ h0.ne', mul_assoc]

variable {F ι κ : Type} [Field F] [Algebra K F] [IsCurve F]
variable [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ]

/-- Use strict degree comparison on a real linear combination of divisors. -/
private theorem compare [HeightMachine] (x : ι → F) (t : Fin 3 → F)
    (hx : ∀ i, x i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (V : Divisor F) {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv x) : ℝ) < c * (deg (lineDiv t) - (deg V : ℝ))) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ A, ∀ P : Place F,
      hgt (P.res ∘ x) ≤ c * (α * hgt (P.res ∘ t) - divHt P V) + A := by
  obtain ⟨α, h0, h1, ha⟩ := shrink h
  obtain ⟨B, hB⟩ :=
    divHt_lower ![lineDiv x, lineDiv t, V] ![-1, c * α, -c] (by
      simp [Fin.sum_univ_three]
      linear_combination ha)
  obtain ⟨X, hX⟩ := divHt_lineDiv x hx
  obtain ⟨T, hT⟩ := divHt_lineDiv t ht
  refine ⟨α, h0, h1, X + c * α * T - B, fun P => ?_⟩
  have hb := hB P
  simp [Fin.sum_univ_three] at hb
  simp only [Function.comp_def]
  linear_combination hb + (abs_le.mp (hX P)).1 + c * α * (abs_le.mp (hT P)).2

private theorem curve_eventually [FunctionFieldTheory] [HeightMachine] (H : Triple)
    (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (z : κ → F) (hz : ∀ i, z i ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv x) : ℝ) < c * (2 * (genus F : ℝ) - 2 + (marks z).ncard))
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ i, P.res (x i) ∈ E) → (∀ i, P.res (z i) ∈ E) →
      hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + C * cost u E := by
  classical
  obtain ⟨t, V, ht, hs, hV, hm, hd⟩ := exists_marked_triple z
  obtain ⟨α, h0, h1, A, hA⟩ :=
    compare x t hx ht V hc (h.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hc.le))
  obtain ⟨B, hB⟩ := triple_form H h0 h1 (half_pos hu)
  obtain ⟨s, D, hD⟩ := rad_compare t z ht hz V hV hm

  obtain ⟨k, _, hk⟩ := HeightMachine.res_mem _ hgen (s ∪ Finset.univ.image t)
  obtain ⟨M, hM⟩ := bound_sup_cost k hu
  refine ⟨|A + c * D| + c * |B| * M, ?_⟩
  have et : ∀ᶠ P : Place F in cofinite, ∀ i, P.res (t i) ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (ht i)
  have ez : ∀ᶠ P : Place F in cofinite, ∀ i, P.res (z i) ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (hz i)
  filter_upwards [hD, hk, et, ez] with P hDP hmem htP hzP
  intro E _ hEx hEz
  let L := E ⊔ k
  let : NumberField L := {}
  have hEL : E ≤ L := le_sup_left
  specialize hmem L le_sup_right (by rintro _ ⟨i,rfl⟩; exact hEL (hEx i))

  specialize hB L (P.res ∘ t)
    (fun i => hmem _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem t (Finset.mem_univ i)))) htP
    (by
      simp only [Function.comp_apply]
      rw [← P.res_sum (fun i _ => P.reg_of_res_ne (htP i)), hs, P.res_zero])
  have count : rad L (P.res ∘ t) ≤ rad E (P.res ∘ z) + divHt P V + D :=
    (hDP L (fun _ h => hmem _ (Finset.mem_union_left _ h))).trans
      (add_le_add_left (add_le_add_left (rad_anti hEL hEz hzP) _) _)
  have term : B * cost (u / 2) L ≤ |B| * (M * cost u E) :=
    mul_le_mul (le_abs_self _) (hM E) (cost_pos _ _).le (abs_nonneg _)
  have slack := (le_abs_self (A + c * D)).trans
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_cost E hu.le))
  linear_combination hA P + c * (hB + count + term) + slack

private theorem curve_estimate [FunctionFieldTheory] [HeightMachine] (H : Triple)
    (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (z : κ → F) (hz : ∀ i, z i ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv x) : ℝ) < c * (2 * (genus F : ℝ) - 2 + (marks z).ncard))
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ (P : Place F) (E : Num) [NumberField E],
      (∀ i, P.res (x i) ∈ E) → (∀ i, P.res (z i) ∈ E) →
      hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + C * cost u E := by
  obtain ⟨A, hA⟩ := curve_eventually H x hx hgen z hz hc h hu
  obtain ⟨B, hB⟩ := ((eventually_cofinite.mp hA).image (fun P => hgt (P.res ∘ x))).bddAbove
  refine ⟨max A |B|, ?_⟩
  intro P E _ hEx hEz
  by_cases hp : hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + A * cost u E
  · exact hp.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (cost_pos _ _).le) _)
  have hb : hgt (P.res ∘ x) ≤ B := hB ⟨P, fun hh => hp (hh E hEx hEz), rfl⟩
  calc
    _ ≤ |B| := hb.trans (le_abs_self _)
    _ ≤ |B| * cost u E := le_mul_of_one_le_right (abs_nonneg _) (one_le_cost E hu.le)
    _ ≤ max A |B| * cost u E :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (cost_pos _ _).le
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hc.le (rad_nonneg _ _))

public theorem suff [FunctionFieldTheory] [HeightMachine] (H : Triple) : Sufficiency := by
  intro F _ _ _ x hx hgen c hc h u hu
  rcases h with g | d
  · let z : Unit → F := fun _ => 1
    let a := |(deg (lineDiv x) : ℝ)| + 1
    have ha : 0 < a := by unfold a; positivity
    obtain ⟨C, hC⟩ := curve_estimate H x hx hgen z (fun _ => one_ne_zero) ha
      (by
        have lt : (deg (lineDiv x) : ℝ) < a := (le_abs_self _).trans_lt (lt_add_one _)
        refine lt.trans_le (le_mul_of_one_le_right ha.le ?_)
        have gg : 2 ≤ (genus F : ℝ) := by exact_mod_cast g
        linarith [(Nat.cast_nonneg (marks z).ncard : (0 : ℝ) ≤ _)])
      hu
    refine ⟨C, ?_⟩
    intro P E _ hEx
    have hm : ∀ i, P.res (z i) ∈ E := by simp [z]
    specialize hC P E hEx hm
    have r : rad E (P.res ∘ z) = 0 := by
      simp [Function.comp_def, rad_eq hm, radical]
    rw [r, mul_zero, zero_add] at hC
    exact hC.trans (le_add_of_nonneg_left (mul_nonneg hc.le (rad_nonneg _ _)))
  · obtain ⟨C, hC⟩ := curve_estimate H x hx hgen x hx hc d hu
    exact ⟨C, fun P E _ hm => hC P E hm hm⟩

end OAI.NumberTheory.Vojta.Unbounded.Four
