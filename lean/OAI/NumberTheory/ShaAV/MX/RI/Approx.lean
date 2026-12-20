module
public import OAI.NumberTheory.ShaAV.MX.RI.Short
public import OAI.NumberTheory.ShaFiniteness.Adelic.CRT
import OAI.NumberTheory.ShaFiniteness.Green.World
import OAI.NumberTheory.RankCircuits.Place.Product

/-!
# Two adelic estimates for short coefficients

We use the adelic approximation theorem from `ShaFiniteness` in two
different ways:

* simultaneous **unit precision** at all finite places (including where
  targets may have denominators);
* prescribed **residues** above fixed finitely many primes.

In the second case we only need a constant upper bound for the cost,
independent of the residues; in the first it is important that the
archimedean bound be independent of the targets even as new primes
are involved.
-/

public section

namespace SAV.MX.RI

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter Real

/-- Liouville inequality in terms of the uniform cost, at fixed field
and fixed set of possible denominators. -/
lemma exists_inv_cost (K : Amb) [NumberField K] {S : Set Nat.Primes}
    (hS : S.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ}, 0 ≤ a → ∀ {x : ℂ},
      Short K S a x → Short K Set.univ (C * a) x⁻¹ := by
  classical
  let Good (v : Place K) :=
    ∀ (a : ℝ) (x : K), Short K S a x → v.abs x ≤ 1
  have hg : ∀ᶠ v in cofinite, Good v := by
    rw [cofinite_place_iff]
    have hs : ∀ᶠ p in cofinite, p ∉ S := by simpa [eventually_cofinite]
    filter_upwards [hs] with p hp e a x hx
    rw [place_abs]
    exact hx.integral e hp
  rw [eventually_cofinite] at hg
  let s := hg.toFinset
  refine ⟨s.card, by positivity, ?_⟩
  intro a ha x hx
  refine ⟨K.inv_mem hx.mem, fun _ hp ↦ (hp trivial).elim, fun w ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0, exp_nonneg]
  let y : K := ⟨x,hx.mem⟩
  let l (v : Place K) := log (v.abs y)
  let b (v : Place K) := if v ∈ s then a else 0
  have hl : ∀ᶠ v in cofinite, l v = 0 := cofinite_log y
  have sb : Function.support b ⊆ (s : Set (Place K)) := by
    exact fun v hv ↦ by_contra fun h ↦ hv (if_neg h)
  have hb : ∀ᶠ v in cofinite, b v = 0 := s.finite_toSet.subset sb
  rw [map_inv₀, ← log_le_iff_le_exp (inv_pos.mpr (w.v.pos hx0)), log_inv]
  calc
    -log (w.v x) ≤ b (place K w) - l (place K w) := by
      unfold l b
      rw [place_abs]
      rw [show (y : ℂ) = x from rfl, le_sub_iff_add_le, neg_add_cancel]
      split <;> positivity
    _ ≤ ∑ᶠ v, (b v - l v) := by
      apply single_le_finsum (place K w) (f := fun v ↦ b v - l v)
      · change ∀ᶠ v in cofinite, b v - l v = 0
        filter_upwards [hb,hl] with v hv hv' using by rw [hv,hv',sub_zero]
      · intro v
        rw [sub_nonneg]
        unfold b l
        split
        · obtain ⟨w',rfl⟩ := place_surjective K v
          rw [place_abs]
          exact (log_le_iff_le_exp (w'.v.pos hx0)).mpr (hx.bound w')
        · rename_i hv
          have h : Good v := by simpa [s] using hv
          exact log_nonpos (v.abs.nonneg _) (h a y hx)
    _ = _ := by
      have : ∑ᶠ v, l v = 0 := finsum_log _
      rw [finsum_sub_distrib hb hl, this, sub_zero, finsum_eq_sum_of_support_subset _ sb]
      simpa using Finset.sum_congr (rfl : s = s) (g := fun _ ↦ a)
        (show ∀ v ∈ s, b v = a from fun _ hv ↦ if_pos hv)

variable {K : Amb} [NumberField K]

lemma cofinite_integral {x : ℂ} (hx : x ∈ K) :
    ∀ᶠ p in cofinite, ∀ e : Pad p, (World.fin e).v x ≤ 1 := by
  filter_upwards [cofinite_place_iff.mp (cofinite_log (⟨x,hx⟩ : K))]
    with p hp e
  by_cases hx0 : x = 0
  · simp [hx0]
  specialize hp e
  rw [place_abs] at hp
  rw [← exp_zero, ← log_le_iff_le_exp ((World.fin e).v.pos hx0)]
  exact hp.le

/-- Unit precision. Keep log house bounds for the approximants. -/
lemma approx_unit {A : ℝ} (ha : 0 ≤ A) (f : (p : Nat.Primes) → Pad p → ℂ)
    (hk : ∀ p e, f p e ∈ K)
    (hb : ∀ p e, (World.fin e).v (f p e) ≤ exp A)
    (hf : ∀ᶠ p in cofinite, ∀ e, (World.fin e).v (f p e) ≤ 1) :
    ∃ x : ℂ, Short K Set.univ (A + |adelicCost K|) x ∧
      ∀ p e, IsRep K e → (World.fin e).v (x - f p e) ≤ 1 := by
  classical
  rw [eventually_cofinite] at hf
  obtain ⟨x,hx,hx',hxa⟩ := adelic_target K hf.toFinset 0 f fun p _ e _ ↦
    (show K ≤ K ⊔ padQ e from le_sup_left) (hk p e)
  have hm p e (he : IsRep K e) : (World.fin e).v (x - f p e) ≤ 1 := by
    by_cases hp : p ∈ hf.toFinset
    · simpa [World.v_fin] using hx p hp e he
    · have hv := hx' p hp (padRes K e)
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hp
      rw [sub_eq_add_neg]
      exact (Mist.Ultra.na ..).trans (max_le hv (by simpa using hp e))
  refine ⟨x, ⟨x.2, fun _ hp ↦ (hp trivial).elim, ?_⟩, hm⟩
  rintro (g|@⟨p,e⟩)
  · let σ : Arch K := g.toRingHom.comp K.val.toRingHom
    apply le_trans (hxa σ)
    refine exp_le_exp.mpr ?_
    simpa using (le_abs_self (adelicCost K)).trans (le_add_of_nonneg_left ha)
  · obtain ⟨d,hd,hd'⟩ := exists_rep K e
    rw [World.v_fin, hd' x x.property, ← World.v_fin]
    apply le_trans (b := exp A) _ (exp_le_exp.mpr (le_add_of_nonneg_right (abs_nonneg _)))
    rw [← sub_add_cancel (x : ℂ) (f p d)]
    exact (Mist.Ultra.na ..).trans (max_le ((hm p d hd).trans (one_le_exp ha)) (hb p d))

/-- Bounded cost CRT with prescribed residues at a fixed set of primes.
The result is integral at all finite places. -/
lemma approx_residue (K : Amb) [NumberField K] {T : Set Nat.Primes} (hT : T.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : (p : Nat.Primes) → Pad p → ℂ,
    (∀ p ∈ T, ∀ e, f p e ∈ K ∧ (World.fin e).v (f p e) ≤ 1) →
    ∃ x : ℂ, Short K ∅ C x ∧
      ∀ p ∈ T, ∀ e, IsRep K e → (World.fin e).v (x - f p e) < 1 := by
  classical
  let s := hT.toFinset
  let C := adelicCost K + ∑ p ∈ s, log p.val
  refine ⟨|C|, abs_nonneg C, fun f hf ↦ ?_⟩
  obtain ⟨x,hx,hx',hxa⟩ := adelic_target K s (fun _ ↦ 1) f fun p hp e _ ↦
    (show K ≤ K ⊔ padQ e from le_sup_left) (hf p (by simpa [s] using hp) e).1
  have hm p (hp : p ∈ T) (e : Pad p) (he : IsRep K e) : (World.fin e).v (x - f p e) < 1 := by
    apply lt_of_le_of_lt (hx p (by simpa [s] using hp) e he)
    rw [pow_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
  have hi {p} (e : Pad p) : (World.fin e).v x ≤ 1 := by
    by_cases hp : p ∈ T
    · obtain ⟨d,hd,hd'⟩ := exists_rep K e
      rw [World.v_fin, hd' x x.property, ← World.v_fin,
        ← sub_add_cancel (x : ℂ) (f p d)]
      exact (Mist.Ultra.na ..).trans (max_le (hm p hp d hd).le (hf p hp d).2)
    · exact hx' p (by simpa [s] using hp) (padRes K e)
  refine ⟨x, ⟨x.2, fun e _ ↦ hi e, ?_⟩, hm⟩
  rintro (g|e)
  · let σ : Arch K := g.toRingHom.comp K.val.toRingHom
    apply le_trans (hxa σ)
    simpa [C] using exp_le_exp.mpr (le_abs_self C)
  · exact (hi e).trans (one_le_exp (abs_nonneg _))

end SAV.MX.RI
