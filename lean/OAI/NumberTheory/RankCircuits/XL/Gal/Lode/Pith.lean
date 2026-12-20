module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Branch
public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Eigen
public import OAI.NumberTheory.RankCircuits.XL.Gal.Packet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hq : q ≠ p) {r : LRes p q} (Y : Lifting r)

lemma residual_period (r : LRes p q) {w} (hw : w ∈ wild q) :
    ∃ k : ℕ, r.rho w ^ (q.val ^ k) = 1 := by
  have h : ∀ᶠ g in 𝓝 1, r.rho g = 1 :=
    r.continuous.continuousAt.eventually (show ∀ᶠ x in 𝓝 (r.rho 1), x = 1 by simp)
  obtain ⟨k,hk⟩ := ((wild_tendsto hw).eventually h).exists
  exact ⟨k, by rw [← map_pow]; exact hk⟩

lemma tau_period (r : LRes p q) : ∃ n : ℕ, ¬ q.val ∣ n ∧ r.rho (tau q) ^ n = 1 := by
  have h : ∀ᶠ g in 𝓝 1, r.rho g = 1 :=
    r.continuous.continuousAt.eventually (show ∀ᶠ x in 𝓝 (r.rho 1), x = 1 by simp)
  obtain ⟨n,hn,e⟩ := (gentle_tau q).hit h
  exact ⟨n,hn,by rw [← map_pow]; exact e⟩

lemma residual_finite (r : LRes p q) (g) : IsOfFinOrder (r.rho g) :=
  isOfFinOrder_iff_isUnit.mpr (r.rho.toHomUnits g).isUnit

include hq

lemma not_dvd : ¬ p.val ∣ q.val :=
  fun e => hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp e).symm)

lemma cyc {i} (hi : i ∈ inertia q) : locCyc p q i = 1 := cycl_unram hq.symm hi

lemma det (r : LRes p q) {i} (hi : i ∈ inertia q) : (r.rho i).det = 1 := by
  rw [r.det, cyc hq hi, Units.val_one, map_one]

lemma detY {i} (hi : i ∈ inertia q) : (Y.rho i).det = 1 := by
  rw [Y.det, cyc hq hi, Units.val_one, map_one]

open IsUltrametricDist in
lemma wild_iff {w} (hw : w ∈ wild q) : Y.rho w = 1 ↔ r.rho w = 1 := by
  refine ⟨fun e => (Y.reduction w).unique (by rw [e]; exact .one), fun e => ?_⟩
  let E (g) := Y.rho g - 1
  let X := E w
  obtain ⟨⟨i,j⟩, hmax⟩ := Finite.exists_max fun ij : Fin 2 × Fin 2 => ‖X ij.1 ij.2‖
  apply sub_eq_zero.mp
  by_cases hp : 0 < ‖X i j‖
  swap
  · exact Matrix.ext fun s t => norm_le_zero_iff.mp ((hmax (s,t)).trans (not_lt.mp hp))
  exfalso
  have h (n : ℕ) : ‖E (w^n) i j - n * X i j‖ < ‖X i j‖ := by
    induction n with
    | zero => simpa [E] using hp
    | succ n ih =>
      have he : E (w^(n+1)) = E (w^n) + X + E (w^n) * X := by
        unfold X E; rw [pow_succ, map_mul]; noncomm_ring
      rw [he, Matrix.add_apply, Matrix.add_apply, Nat.cast_succ, add_mul, one_mul,
        add_sub_right_comm, add_sub_add_right_eq_sub]
      refine (norm_add_le_max ..).trans_lt (max_lt ih ?_)
      rw [Matrix.mul_apply]
      obtain ⟨k,_,hle⟩ := exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty
        (fun k => E (w^n) i k * X k j)
      apply hle.trans_lt
      rw [norm_mul]
      have hlt : ‖E (w^n) i k‖ < 1 := (Y.reduction (w^n) i k).close (by
        rw [map_pow, e, one_pow]; exact MatRed.one i k)
      exact (mul_le_mul_of_nonneg_left (hmax (k,j)) (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left hp hlt)
  have ht : Continuous fun g => ‖E g i j‖ :=
    ((Y.continuous.sub continuous_const).matrix_elem ..).norm
  have hh : ∀ᶠ g in 𝓝 1, ‖E g i j‖ < ‖X i j‖ :=
    ht.continuousAt.eventually (gt_mem_nhds (by simpa [E] using hp))
  obtain ⟨k,hk⟩ := ((wild_tendsto hw).eventually hh).exists
  have hc : ‖↑(q.val^k) * X i j‖ < ‖X i j‖ := by
    rw [← sub_sub_self (E (w^(q.val^k)) i j) (↑(q.val^k) * X i j)]
    rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans_lt (max_lt hk (by rw [norm_neg]; exact h _))
  rw [norm_mul, Nat.cast_pow, norm_pow, norm_nat_unit p (not_dvd hq), one_pow, one_mul] at hc
  exact hc.false

lemma wild_finite {w} (hw : w ∈ wild q) : IsOfFinOrder (Y.rho w) := by
  obtain ⟨k,hk⟩ := residual_period r hw
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q.val^k, pow_pos q.2.pos k, ?_⟩
  rw [← map_pow, wild_iff hq Y ((wild q).pow_mem hw _), map_pow, hk]

lemma wild_rigid {w} (hw : w ∈ wild q) {k : ℕ} (h : (Y.rho w - 1)^k = 0) :
    Y.rho w = 1 := by
  have d := detY hq Y (wild_le_inertia q hw)
  refine Two.finite_pos d (wild_finite hq Y hw) ?_
  have hs := congrArg Matrix.det h
  rw [Matrix.det_pow, Two.det_sub_one d, Matrix.det_zero] at hs
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hs)).symm

omit hq

/-- Agreeing modulo wild and after applying residual ρ suffices. -/
def cut := QuotientGroup.mk' (wild q)

lemma cut_one {w : GLoc q} : cut w = 1 ↔ w ∈ wild q :=
  QuotientGroup.eq_one_iff _

lemma brings {G M : Type*} [Group G] [Monoid M] (f : G →* M) (u v : G) :
    f u = f v ↔ f (u / v) = 1 := by
  constructor
  · intro e; rw [div_eq_mul_inv, map_mul, e, ← map_mul, mul_inv_cancel, map_one]
  intro e
  exact (congrArg f (div_mul_cancel u v)).symm.trans (by rw [map_mul, e, one_mul])

def sample (r : LRes p q) : Mat (ZMod p) → wild q :=
  Function.invFun fun w : wild q => r.rho w

include hq

lemma transport {u v} (h : cut u = cut v) (e : r.rho u = r.rho v) : Y.rho u = Y.rho v := by
  have hw := cut_one.mp ((brings _ _ _).mp h)
  rwa [brings, wild_iff hq Y hw, ← brings]

lemma commutes {g} (hg : r.rho g = 1) {w} (hw : w ∈ wild q) :
    Commute (Y.rho g) (Y.rho w) := by
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul]
  exact transport hq Y (by simp [cut_one.mpr hw]) (by simp [hg])

lemma sample_rho {w} (hw : w ∈ wild q) :
    Y.rho (sample r (r.rho w)) = Y.rho w :=
  transport hq Y (by rw [cut_one.mpr hw]; exact cut_one.mpr (Subtype.property _))
    (Function.invFun_eq (f := fun w : wild q => r.rho w) ⟨⟨w,hw⟩, rfl⟩)

lemma finite_of_tau (hf : IsOfFinOrder (Y.rho (tau q))) : Y.FinIn := by
  have he := hf.finite_powers.mul (Set.finite_range (fun a => Y.rho (sample r a)))
  rw [Lifting.FinIn]
  refine he.subset (Set.range_subset_iff.mpr fun i => spread i.2 (he.isClosed.preimage Y.continuous)
    (fun n w hw => ?_))
  rw [map_mul, map_pow]
  exact Set.mul_mem_mul ⟨n,rfl⟩ ⟨_, sample_rho hq Y hw⟩

omit hq

lemma finite_order (hf : Y.FinIn) {i} (hi : i ∈ inertia q) :
    IsOfFinOrder (Y.rho i) := by
  have : IsOfFinOrder (Y.rho.toHomUnits i) := by
    refine finite_powers.mp ((Set.Finite.preimage (Set.injOn_of_injective Units.val_injective)
      hf).subset ?_)
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨i^n, (inertia q).pow_mem hi n⟩, (by simp)⟩
  obtain ⟨n,hn,e⟩ := this.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by simpa using congrArg Units.val e⟩
