module
public import OAI.NumberTheory.RankCircuits.XL.North.Air

/-! # Norms in unramified extensions

If inertia fixes x and f^d fixes x, resolve over the d-th unramified field
using the traces of x times powers of roots of unity. Fourier inversion
using a primitive (p^d-1)-st root. An exact norm witness over ℚp drops out.
Here f is any arithmetic Frobenius. -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

variable {p}
open IsUltrametricDist

@[expose] def chill (f : GLoc p) (d : ℕ) (x : QL p) : QL p :=
  ∑ i ∈ Finset.range d, (f ^ i) x

lemma norm_chill (f : GLoc p) (d : ℕ) (x : QL p) : ‖chill f d x‖ ≤ ‖x‖ := by
  exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => (norm_gloc _ x).le

variable {f : GLoc p} {d : ℕ} {x : QL p}

lemma inertia_fixed_map (h : ∀ g ∈ inertia p, g x = x) (k : GLoc p) :
    ∀ g ∈ inertia p, g (k x) = k x := by
  intro g hg
  simpa using congrArg k (h _ (Subgroup.Normal.conj_mem' inferInstance g hg k))

lemma Froben.chill_mem (hf : Froben p f) (hi : ∀ g ∈ inertia p, g x = x) (h : (f ^ d) x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = chill f d x := by
  apply hf.fixed
  · intro g hg
    rw [chill, map_sum]
    exact Finset.sum_congr rfl fun _ _ => inertia_fixed_map hi _ g hg
  rw [chill, map_sum]
  simpa only [pow_zero, AlgEquiv.one_apply, add_left_inj, AlgEquiv.mul_apply, Finset.sum_range_succ, h, pow_succ'] using
    (Finset.sum_range_succ' (fun i : ℕ => (f ^ i) x) d).symm

/-- Fourier inversion, avoiding any division by d. -/
lemma chill_resolve (hd : 0 < d) {n : ℕ} {z : QL p}
    (hz : z ^ n = 1) (hz' : z ≠ 0)
    (hm : ∀ i < d, i ≠ 0 → (f ^ i) z ≠ z) (x : QL p) :
    ∑ j ∈ Finset.range n, chill f d (x * z ^ j) * z⁻¹ ^ j = x * n := by
  simp only [chill, Finset.sum_mul, map_mul, map_pow, mul_assoc, ← mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
  · simp [hz']
  · intro i hi hi'
    have he : (f ^ i) z * z⁻¹ ≠ 1 := by
      rw [← div_eq_mul_inv, Ne, div_eq_one_iff_eq hz']; exact hm _ (Finset.mem_range.mp hi) hi'
    rw [geom_sum_eq he, mul_pow, ← map_pow, inv_pow, hz, map_one, inv_one, one_mul,
      sub_self, zero_div, mul_zero]

lemma Froben.root_iter (hf : Froben p f) {n : ℕ} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) (i : ℕ) :
    (f ^ i) x = x ^ (p : ℕ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hf.root_action hx hn, map_pow, ih,
      pow_succ, pow_mul]

lemma Froben.cycle (hf : Froben p f) (hd : 0 < d) (hx : IsPrimitiveRoot x ((p : ℕ)^d - 1)) :
    (f ^ d) x = x ∧ ∀ i < d, i ≠ 0 → (f ^ i) x ≠ x := by
  have hgt (i : ℕ) (hi : i ≠ 0) : 1 < (p : ℕ)^i := one_lt_pow₀ p.2.one_lt hi
  constructor
  · rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)]
    nth_rw 1 [← Nat.sub_add_cancel (hgt d hd.ne').le]
    rw [pow_succ, hx.pow_eq_one, one_mul]
  intro i hi hi' h
  rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)] at h
  have h₁ := pow_lt_pow_right₀ p.2.one_lt hi
  have h₂ := hgt i hi'
  exact (by omega : ¬ (p : ℕ)^d - 1 ≤ (p : ℕ)^i - 1)
    (Nat.le_of_dvd (by omega) (hx.dvd_of_pow_eq_one _ (by
      apply mul_right_cancel₀ (hx.ne_zero (by omega))
      rw [← pow_succ, Nat.sub_add_cancel h₂.le, h, one_mul])))

lemma norm_nat_unit (p : Nat.Primes) {n : ℕ} (hn : ¬(p : ℕ) ∣ n) : ‖(n : QL p)‖ = 1 := by
  rw [← small_ne_zero, small_natCast]
  exact mt (CharP.cast_eq_zero_iff _ (p : ℕ) _).mp hn

lemma unram_norm (h : ∀ g ∈ inertia p, g x = x) : ∃ y : ℚ_[p], ‖x‖ = ‖y‖ := by
  obtain ⟨f,hf⟩ := exists_froben p
  obtain ⟨d,hd,e⟩ := gal_period _ f x
  let n := (p : ℕ)^d - 1
  have ht : ¬(p : ℕ) ∣ n := tame_degree p hd
  have hn : n ≠ 0 := mt (fun e => e.symm ▸ dvd_zero _) ht
  let z := via p (zeta n)
  have hz : IsPrimitiveRoot z n := via_primitive p hn
  obtain ⟨hp,hm⟩ := hf.cycle hd hz
  have hz1 := norm_of_root p hn hz.pow_eq_one
  obtain ⟨j,_,hj⟩ := exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr hn) (fun j => chill f d (x * z^j) * z⁻¹^j)
  rw [chill_resolve hd hz.pow_eq_one (hz.ne_zero hn) hm, norm_mul, norm_nat_unit p ht, mul_one,
    norm_mul, norm_pow, norm_inv, hz1, inv_one, one_pow, mul_one] at hj

  have hi : ∀ g ∈ inertia p, g (x*z^j) = x*z^j := by
    intro g hg
    rw [map_mul, map_pow, h g hg, inertia_root p hg hz.pow_eq_one ht]
  obtain ⟨y,hy⟩ := hf.chill_mem hi (d := d) (by rw [map_mul, map_pow, e, hp])
  refine ⟨y, ?_⟩
  rw [← norm_ratQL p, hy]
  exact le_antisymm hj ((norm_chill ..).trans (by simp [hz1]))

lemma norm_p_pos (p : Nat.Primes) : 0 < ‖((p : ℕ) : QL p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)

lemma unram_zpow (hx : x ≠ 0) (h : ∀ g ∈ inertia p, g x = x) :
    ∃ n : ℤ, ‖x‖ = ‖((p : ℕ) : QL p)‖ ^ n := by
  obtain ⟨y,hy⟩ := unram_norm h
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hy ▸ norm_pos_iff.mpr hx)
  exact ⟨y.valuation, by rw [hy, Padic.norm_eq_zpow_neg_valuation hy0, zpow_neg, norm_p, inv_zpow]⟩

lemma unram_bound (h : ∀ g ∈ inertia p, g x = x) (hx : ‖x‖ < 1) :
    ‖x‖ ≤ ‖((p : ℕ) : QL p)‖ := by
  obtain rfl | h0 := eq_or_ne x 0
  · simp
  obtain ⟨n,hn⟩ := unram_zpow h0 h
  have ha := zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)
  have : 0 < n := by
    by_contra! hn'
    apply hx.not_ge
    simpa [hn] using ha.antitone hn'
  simpa [hn] using ha.antitone (show 1 ≤ n by omega)

lemma finite_orbit (H : Subgroup (GLoc p)) (x : QL p) :
    (Set.range fun g : H => (g : GLoc p) x).Finite :=
  (finite_gal_range ℚ_[p] x).subset (Set.range_subset_iff.mpr fun _ => ⟨_,rfl⟩)

lemma unram_orbit_norm (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ ^ (Set.range fun g : inertia p => (g : GLoc p) x).ncard = ‖((p : ℕ) : QL p)‖ ^ n := by
  classical
  let hs := finite_orbit (inertia p) x
  let s := hs.toFinset
  let y := ∏ z ∈ s, z
  have normz (z) (hz : z ∈ s) : ‖z‖ = ‖x‖ := by
    obtain ⟨g,rfl⟩ := hs.mem_toFinset.mp hz
    exact norm_gloc _ _
  have hy : ‖y‖ = ‖x‖ ^ s.card := by
    rw [show y = ∏ z ∈ s, z from rfl, norm_prod, Finset.prod_congr rfl normz, Finset.prod_const]
  have hy0 : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; exact pow_pos (norm_pos_iff.mpr hx) _)

  rw [Set.ncard_eq_toFinset_card _ hs, ← hy]
  apply unram_zpow hy0
  intro g hg
  dsimp [y]
  rw [map_prod]
  refine Finset.prod_bijective g g.bijective (fun z => ?_) (fun _ _ => rfl)
  rw [hs.mem_toFinset, hs.mem_toFinset]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨g*a,Subgroup.mul_mem _ hg a.2⟩,rfl⟩
  rintro ⟨a,ha⟩
  change (a : GLoc p) x = g z at ha
  exact ⟨⟨g⁻¹*a,Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) a.2⟩,
    show g⁻¹ ((a : GLoc p) x) = z by rw [ha]; simp⟩

lemma norm_rational (hx : x ≠ 0) :
    ∃ (d : ℕ) (m : ℤ), 0 < d ∧ ‖x‖^d = ‖((p : ℕ) : QL p)‖^m := by
  obtain ⟨m,hm⟩ := unram_orbit_norm hx
  exact ⟨_,m,(Set.range_nonempty _).ncard_pos (finite_orbit _ _),hm⟩

lemma orbit_lower {d : ℕ} (hx : ‖x‖^d = ‖((p : ℕ) : QL p)‖) :
    d ≤ (Set.range fun g : inertia p => (g : GLoc p) x).ncard := by
  obtain rfl | hd := eq_or_ne d 0
  · exact Nat.zero_le _
  have h0 : x ≠ 0 := by
    intro e
    rw [e,norm_zero,zero_pow hd] at hx
    exact (norm_p_pos p).ne hx
  obtain ⟨m,hm⟩ := unram_orbit_norm h0

  let c := (Set.range fun g : inertia p => (g : GLoc p) x).ncard
  have hc : (c : ℤ) = m * d := by
    apply (zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective
    dsimp only
    rw [zpow_mul, zpow_natCast, zpow_natCast, ← hm, pow_right_comm, hx]
  apply Nat.le_of_dvd ((Set.range_nonempty _).ncard_pos (finite_orbit _ _))
  exact_mod_cast show (d : ℤ) ∣ c from hc ▸ dvd_mul_left _ _
