module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Head
public import OAI.NumberTheory.RankCircuits.LT.CFT.Prime
public import OAI.NumberTheory.RankCircuits.XL.Seed.Glassy

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

lemma all_v {P : V K → Prop}
    (h : ∀ p, ∀ v : Spot K (some p), P v.prime) (v) : P v := by
  obtain ⟨w,e⟩ := Spot.prime_onto (v:=v) rfl
  exact e ▸ h _ w

lemma div_ext {x y : D K}
    (h : ∀ p, ∀ v : Spot K (some p), x v.prime = y v.prime) : x = y :=
  Finsupp.ext (all_v h)

variable {p : Nat.Primes} (v : Spot K (some p)) (x : Ide K)

lemma norm_digit {z : v.F} (hz : z ≠ 0) :
    ∃ j : ℤ, ‖z‖ = v.prime.digit ^ j := by
  obtain ⟨y,h⟩ := v.dense.exists_dist_lt z (norm_pos_iff.mpr hz)
  rw [← dist_zero_left] at h
  have eq := IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ (ne_of_gt h)
  rw [max_eq_left h.le, dist_zero_left, dist_zero_left] at eq
  have hy : y ≠ 0 := fun e => by simpa [e, hz] using eq.symm
  rw [← eq]
  exact ⟨_, v.prime_norm hy⟩

@[expose] def fee : ℝ := ‖v.place.read x.val‖

lemma fee_def : fee v x = ‖v.place.read x.val‖ := rfl
lemma fee_unit : fee v x = ‖(v.place.readU x).val‖ := rfl
lemma fee_pos : 0 < fee v x := by rw [fee_unit]; exact norm_pos_iff.mpr (Units.ne_zero _)

lemma fee_inv : fee v x⁻¹ = (fee v x)⁻¹ := by
  rw [fee_unit, map_inv, Units.val_inv_eq_inv_val, norm_inv]; rfl

lemma fee_pair :
    (x.val (some p) ∈ B.int K (some p) ∧ x⁻¹.val (some p) ∈ B.int K (some p)) ↔
      ∀ v : Spot K (some p), fee v x = 1 := by
  simp only [B.int_iff, Spot.mem_int, ← forall_and]
  refine forall_congr' fun v => ?_
  change (fee v x ≤ 1 ∧ fee v x⁻¹ ≤ 1) ↔ _
  rw [fee_inv, inv_le_one₀ (fee_pos ..), le_antisymm_iff]

private lemma fee_ord : ∃ D : D K,
    ∀ p, ∀ v : Spot K (some p), fee v x = v.prime.digit ^ D v.prime := by
  have aux : ∀ w : V K, ∃ j : ℤ,
      ∀ p, ∀ v : Spot K (some p), v.prime = w → fee v x = v.prime.digit ^ j := by
    refine all_v fun p v => ?_
    obtain ⟨j,h⟩ := norm_digit v (v.place.readU x).ne_zero
    refine ⟨j, fun q u e => ?_⟩
    obtain rfl : q = p := by rw [← u.prime_p, e, v.prime_p]
    cases Spot.prime_injective e
    exact h
  choose j hj using aux
  obtain ⟨S,s⟩ := off_finset (cofinite_row.mp (x.val.late.and x⁻¹.val.late))
  refine ⟨Finsupp.ofSupportFinite j ((over K S).finite_toSet.subset ?_),
    fun p v => hj _ p v rfl⟩
  refine all_v fun p v hv => mem_over.mpr ?_
  rw [v.prime_p]
  by_contra hh
  apply hv
  refine v.prime.digit_anti.injective ?_
  rw [zpow_zero, ← hj _ p v rfl]
  exact (fee_pair x).mp (s _ hh) v

def bill : D K := (fee_ord x).choose

lemma bill_digit : fee v x = v.prime.digit ^ bill x v.prime :=
  (fee_ord x).choose_spec _ _

lemma bill_zero : bill x v.prime = 0 ↔ fee v x = 1 := by
  rw [bill_digit, ← zpow_zero v.prime.digit]
  exact v.prime.digit_anti.injective.eq_iff.symm

lemma bill_one : bill (1 : Ide K) = 0 :=
  div_ext (fun p v => (bill_zero v 1).mpr (by simp [fee_def]))

lemma bill_mul (y) : bill (x * y) = bill x + bill y := by
  refine div_ext fun p v => v.prime.digit_anti.injective ?_
  rw [Finsupp.add_apply, zpow_add₀ v.prime.digit_pos.ne',
    ← bill_digit, ← bill_digit, ← bill_digit]
  simp [fee_def, norm_mul]

lemma bill_div (y) : bill (x / y) = bill x - bill y := by
  rw [eq_sub_iff_add_eq, ← bill_mul, div_mul_cancel]

@[expose] def tally : Additive (Ide K) →+ D K where
  toFun x := bill x.toMul
  map_zero' := bill_one
  map_add' _ _ := bill_mul ..

lemma bill_diag (a : Kˣ) : bill (Ade.diagU a) = divisor (a : K) := by
  refine div_ext fun p v => v.prime.digit_anti.injective ?_
  rw [← bill_digit]
  change ‖v.place.read (Ade.diag (a : K))‖ = _
  rw [Place.read_diag]
  exact v.prime_norm a.ne_zero

lemma bill_arch (y : (B K none)ˣ) : bill (Ade.postU none y) = 0 := by
  refine div_ext fun p v => (bill_zero v _).mpr ?_
  change ‖v.read (Ade.post none y.val (some p))‖ = 1
  rw [Ade.post_apply_of_ne (by simp), map_one, norm_one]

lemma digit_p (h : Glassy K p) : v.prime.digit = (p.val : ℝ)⁻¹ := by
  simpa [h.e _ v.prime_p] using v.prime.digit_e

lemma glass_deg (h : Glassy K p) : v.deg = v.prime.f := by
  rw [v.deg_prime, h.e _ v.prime_p, one_mul]

lemma bill_P (h : Glassy K p) : bill v.P = v.prime.atom := by
  refine div_ext fun q w => w.prime.digit_anti.injective ?_
  rw [← bill_digit, V.atom_apply]
  change ‖w.place.read (v.place.post v.pi.val)‖ = _
  split
  · rename_i e
    obtain rfl : p=q := by rw [← v.prime_p, e, w.prime_p]
    cases Spot.prime_injective e
    rw [Place.read_post, zpow_one, digit_p _ h, Spot.coe_pi,
      ← map_natCast (algebraMap ℚ_[p] v.F), norm_algebraMap', Padic.norm_p]
  · rw [Place.read_post_of_ne, norm_one, zpow_zero]
    intro e
    have : q = p := by simpa using congrArg Place.row e
    subst q
    cases e
    contradiction
