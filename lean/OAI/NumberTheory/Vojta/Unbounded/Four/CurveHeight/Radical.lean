module

public import OAI.NumberTheory.Vojta.Unbounded.Four.MarkedDivisor
public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.LocalSlopes
public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.AdelicCharges
import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic

/-!
# Radical comparison on a curve

Suppose marks of x contained in marks of y and effective divisor D (union).
We compare the radical of x to that of y plus height for D, with coefficient
**one**, when a finite set of evaluations lie in the field.

* The spread (largest local log difference) detects charge in the radical;
  its slope is supported exactly on marks. Hence we get a local spread comparison
  with a large coefficient by tropical transfer.
* Each charge for x is covered by: a charge for y; a positive local height for D
  (which must be at least one step); or in the remaining case the error term from
  the spread comparison. The large coefficient drops out.

We also allow a specified prime where, instead of counting on the left, we take
advantage of a lower bound on the right for savings.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

open OAI.NumberTheory.Transcendence.Arith Filter

variable {F : Type} [Field F] [Algebra K F]
variable {ι κ : Type}

section

variable [Fintype ι] [Nonempty ι]

private def spread {G : Type} [AddCommGroup G] [SemilatticeSup G] (f : ι → G) : G :=
  Finset.univ.sup' Finset.univ_nonempty fun ij : ι × ι => f ij.1 - f ij.2

private lemma spread_nonneg {G : Type} [AddCommGroup G] [SemilatticeSup G] (f : ι → G) :
    0 ≤ spread f := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  unfold spread
  rw [← sub_self (f i)]
  exact Finset.le_sup' (fun ij => f ij.1 - f ij.2) (Finset.mem_univ (i, i))

private lemma spread_nonpos {G : Type} [AddCommGroup G] [SemilatticeSup G]
    [IsOrderedAddMonoid G] (f : ι → G) :
    spread f ≤ 0 ↔ ∀ i j, f i = f j := by
  simp only [spread, Finset.sup'_le_iff, Finset.mem_univ, forall_const, Prod.forall, sub_nonpos]
  exact ⟨fun h i j => le_antisymm (h i j) (h j i), fun h i j => (h i j).le⟩

private def slope (x : ι → F) : Divisor F :=
  spread (fun i => -divs (x i))

private def value (x : ι → F) : Place F → Emb K → ℝ :=
  spread (fun i => ld (x i))

private lemma value_nonpos (x : ι → F) (P : Place F) (hx : ∀ i, P.res (x i) ≠ 0)
    (v : Emb K) :
    value x P v ≤ 0 ↔ ∀ i j, v.abv (P.res (x i)) = v.abv (P.res (x j)) := by
  rw [value, spread, Finset.sup'_apply, Finset.sup'_apply]
  refine (spread_nonpos (fun i => ld (x i) P v)).trans ?_
  exact ⟨fun h i j => Real.log_injOn_pos (v.abv.pos (hx i)) (v.abv.pos (hx j)) (h i j),
    fun h i j => congrArg Real.log (h i j)⟩

variable [IsCurve F] [FinitenessOfSupport]

private lemma spread_tropical (x : ι → F) : Tropical (slope x) (value x) :=
  Tropical.sup' _ Finset.univ_nonempty fun _ => (ld_tropical _).sub (ld_tropical _)

private lemma slope_pos (x : ι → F) (P : Place F) :
    0 < slope x P ↔ P ∈ marks x := by
  have e : slope x P = spread (fun i => (-divs (x i)) P) :=
    Finset.apply_sup'_eq_sup'_comp _ (fun D : Divisor F => D P)
      (fun _ _ => Finsupp.sup_apply ..)
  simp [e, ← not_le, spread_nonpos, marks]

private lemma slope_le [Fintype κ] [Nonempty κ]
    (x : ι → F) (y : κ → F) (D : Divisor F) (hD : 0 ≤ D)
    (hs : marks x ⊆ marks y ∪ D.support) :
    ∃ n : ℕ, slope x ≤ n • (slope y + D) := by
  refine ⟨(deg (slope x)).toNat, fun P => ?_⟩
  rw [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.add_apply]
  have hy : 0 ≤ slope y P := (show 0 ≤ slope y from spread_nonneg _) P
  rcases le_or_gt (slope x P) 0 with h | h
  · exact h.trans (mul_nonneg (Int.natCast_nonneg _) (add_nonneg hy (hD P)))
  have hp : 0 < slope y P + D P := by
    rcases hs ((slope_pos x P).mp h) with hm | hm
    · exact add_pos_of_pos_of_nonneg ((slope_pos y P).mpr hm) (hD P)
    · exact add_pos_of_nonneg_of_pos hy
        (lt_of_le_of_ne' (hD P) (Finsupp.mem_support_iff.mp hm))
  have hdeg : slope x P ≤ deg (slope x) := coeff_le_deg (spread_nonneg _) P
  exact hdeg.trans ((Int.self_le_toNat _).trans
    (le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)))

end

variable [IsCurve F] [RiemannRochBounds]
variable [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

private lemma compare_charge
    (x : ι → F) (y : κ → F) (D : Divisor F) (hD : 0 ≤ D)
    (hs : marks x ⊆ marks y ∪ D.support) :
    ∃ (s : Finset F) (c : Emb K → ℝ), Emb.light c ∧ (∀ v, 0 ≤ c v) ∧
      ∀ (P : Place F), (∀ i, P.res (x i) ≠ 0) → (∀ i, P.res (y i) ≠ 0) →
        ∀ (E : Num) [NumberField E], (∀ a ∈ s, P.res a ∈ E) → ∀ v : Emb K,
        charge E (P.res ∘ x) v ≤ charge E (P.res ∘ y) v + loc P D v + c v := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨n, hn⟩ := slope_le x y D hD hs
  obtain ⟨c, hc, hub⟩ := (spread_tropical x).compare
    (((spread_tropical y).add (loc_tropical D)).nsmul n) hn
  obtain ⟨s, hs⟩ := (spread_tropical x).granularity
  obtain ⟨t, ht⟩ := (loc_tropical D).granularity
  refine ⟨s ∪ t, _, hc.abs, fun _ => abs_nonneg _, fun P hx hy E _ h v => ?_⟩
  have hl : 0 ≤ loc P D v := loc_nonneg P hD v
  have hr := charge_nonneg E (P.res ∘ y) v
  rw [charge]
  split
  · exact add_nonneg (add_nonneg hr hl) (abs_nonneg _)
  next hxx =>
    rcases le_or_gt (loc P D v) 0 with hl' | hl'
    · rw [charge]
      split
      next hyy =>
        have gx := hs P E (fun a ha => h a (Finset.mem_union_left _ ha)) v
          (lt_of_not_ge ((value_nonpos x P hx v).not.mpr hxx))
        have hb := hub P v
        change value x P v ≤ n • (value y P v + loc P D v) + c v at hb
        have gy := (value_nonpos y P hy v).mpr hyy
        apply gx.trans (hb.trans (add_le_add _ (le_abs_self _)))
        exact (nsmul_nonpos (add_nonpos gy hl') n).trans (add_nonneg le_rfl hl)
      · exact (le_add_of_nonneg_right hl).trans (le_add_of_nonneg_right (abs_nonneg _))
    · have g := ht P E (fun a ha => h a (Finset.mem_union_right _ ha)) v hl'
      exact (g.trans (le_add_of_nonneg_left hr)).trans (le_add_of_nonneg_right (abs_nonneg _))

omit [RiemannRochBounds] in
private lemma mean_lower (p : Nat.Primes) {f : Emb K → ℝ} (hf : Emb.light f)
    (hn : ∀ v, 0 ≤ f v) {L : ℝ} (hL : ∀ v, v.base = some p → L ≤ f v) :
    L ≤ Emb.mean K f := by
  apply le_trans _ (Emb.contribution_le_mean (some p) hf hn)
  rw [Emb.contribution_apply]
  obtain ⟨B, hB⟩ := hf.bounded
  exact (Emb.localMean_mem_Icc (b := B) (fun _ =>
    ⟨hL _ rfl, le_of_abs_le (hB _)⟩)).1

private lemma loc_lower (D : Divisor F) (z : F) (m : ℕ)
    (hm : 0 < m) (hz : poles z ≤ m • D) :
    ∃ B, ∀ P v, ld z P v / m ≤ loc P D v + B := by
  have h : -divs z ≤ m • D := le_trans le_sup_left hz
  obtain ⟨c, hc, hub⟩ := (ld_tropical z).compare ((loc_tropical D).nsmul m) h
  obtain ⟨B, hB⟩ := hc.bounded
  refine ⟨B / m, fun P v => ?_⟩
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [div_le_iff₀' hm', mul_add, mul_div_cancel₀ _ hm'.ne']
  apply (hub P v).trans (add_le_add _ (le_of_abs_le (hB v)))
  exact (nsmul_eq_mul _ _).le

public lemma rad_compare_save
    (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (D : Divisor F) (hD : 0 ≤ D) (hs : marks x ⊆ marks y ∪ D.support)
    (p : Nat.Primes) (z : F) (m : ℕ) (hm : 0 < m) (hz : poles z ≤ m • D) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ a ∈ s, P.res a ∈ E) → ∀ M : ℝ,
      (∀ v : Emb K, v.base = some p → M ≤ Real.log (v.abv (P.res z))) →
      rad E (P.res ∘ x) ≤ rad E (P.res ∘ y) + divHt P D - M / m + C := by
  classical
  obtain ⟨s, c, hc, hcn, hcomp⟩ := compare_charge x y D hD hs
  obtain ⟨B, hB⟩ := loc_lower D z m hm hz
  let L := Real.log p.val
  let t := ((Set.finite_range x).union (Set.finite_range y)).toFinset
  refine ⟨s ∪ t, Emb.mean K c + B + L, ?_⟩
  have hevx : ∀ᶠ P : Place F in cofinite, ∀ i, (P.res ∘ x) i ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (hx i)
  have hevy : ∀ᶠ P : Place F in cofinite, ∀ i, (P.res ∘ y) i ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (hy i)
  filter_upwards [hevx, hevy] with P hx hy E _ h M hM
  obtain ⟨lx, ex⟩ := mean_charge E (x := P.res ∘ x)
    (fun i => h (x i) (Finset.mem_union_right _
      (Set.Finite.mem_toFinset _ |>.mpr (.inl (Set.mem_range_self i))))) hx
  obtain ⟨ly, ey⟩ := mean_charge E (x := P.res ∘ y)
    (fun i => h (y i) (Finset.mem_union_right _
      (Set.Finite.mem_toFinset _ |>.mpr (.inr (Set.mem_range_self i))))) hy
  -- Global surplus lower bound, using one prime for savings.
  have surplus :
      M / m - B - L ≤ Emb.mean K
        (fun v => charge E (P.res ∘ y) v + loc P D v + c v - charge E (P.res ∘ x) v) := by
    refine mean_lower p (((ly.add ((loc_tropical D).light P)).add hc).sub lx) ?_ ?_
    · exact fun v => sub_nonneg.mpr (hcomp P hx hy E
        (fun a ha => h a (Finset.mem_union_left _ ha)) v)
    · intro v hv
      have hlow : M / m - B ≤ loc P D v := sub_le_iff_le_add.mpr
        ((div_le_div_of_nonneg_right (hM v hv) (Nat.cast_nonneg m)).trans (hB P v))
      exact sub_le_sub
        ((hlow.trans (le_add_of_nonneg_left (charge_nonneg ..))).trans
          (le_add_of_nonneg_right (hcn v)))
        ((charge_le ..).trans (gamma_le E hv))
  rw [Emb.mean_sub, Emb.mean_add, Emb.mean_add, ex, ey] at surplus
  rw [show divHt P D = Emb.mean K (loc P D) from rfl]
  linarith only [surplus]

public lemma rad_compare
    (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (D : Divisor F) (hD : 0 ≤ D) (hs : marks x ⊆ marks y ∪ D.support) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ a ∈ s, P.res a ∈ E) →
      rad E (P.res ∘ x) ≤ rad E (P.res ∘ y) + divHt P D + C := by
  obtain ⟨s, C, h⟩ := rad_compare_save x y hx hy D hD hs
    ⟨2, Nat.prime_two⟩ 1 1 Nat.one_pos (by simpa)
  refine ⟨s, C, ?_⟩
  filter_upwards [h] with P h E _ hE
  simpa using h E hE 0 (by simp)

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
