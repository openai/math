module

public import OAI.NumberTheory.Langlands.Near.Flat
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates

/-!
# Teich lifts and bounds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands

open FF

variable [Theory]

abbrev Fl (p : ℕ) [Fact p.Prime] := Tilt p (Cp p)
abbrev Glass (p : ℕ) [Fact p.Prime] := B p (Fl p)

variable {p : ℕ} [Fact p.Prime] (I : Region)

/-- Teich lift of a compatible disk sequence. -/
def ice : Snow p →*₀ Glass p I where
  toFun x := B.teich p I x.val
  map_zero' := B.teich_zero
  map_one' := B.teich_one
  map_mul' x y := B.teich_mul x.val y.val (fun _ => x.property) (fun _ => y.property)

lemma gauss_ice {s : ℝ} (hs : s ∈ I) (x : Snow p) :
    B.gauss s (ice I x) = ‖x‖ ^ s :=
  B.gauss_teich hs x.val (fun _ => x.property)

variable [I.IsBounded]

lemma ice_le (x : Snow p) : ‖ice I x‖ ≤ 1 :=
  (B.norm_le_iff ..).mpr fun _ hs => (gauss_ice I hs x).trans_le
    (Real.rpow_le_one (norm_nonneg _) (norm_snow_le x) (I.pos hs).le)

variable (p) in
lemma ice_decay :
    ∃ a : ℝ, 0 < a ∧ ∀ x : Snow p, ‖ice I x‖ ≤ ‖x‖ ^ a := by
  obtain ⟨a,ha,b,_,_,d⟩ := Region.IsBounded.bounds (I := I)
  refine ⟨a,I.pos ha,fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx,map_zero,norm_zero]; positivity
  exact (B.norm_le_iff ..).mpr fun s hs => (gauss_ice I hs x).trans_le
    (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hx) (norm_snow_le x) (d s hs).1)

open Filter Topology

variable (p) in
lemma ice_inv_near (hi : ¬ I.plus) {v : ℝ} (hv : 1 < v) :
    ∃ (d : Snow p) (b : Glass p I), 0 < ‖d‖ ∧ ‖d‖ < 1 ∧
      b * ice I d = 1 ∧ ‖b‖ ≤ v := by
  obtain ⟨_,_,r,hr,_,b⟩ := Region.IsBounded.bounds (I := I)
  have hp : ∀ᶠ x : ℝ in 𝓝 1, x⁻¹ ^ r < v :=
    (show ContinuousAt (fun x : ℝ => x⁻¹ ^ r) 1 from
      (continuousAt_id.inv₀ one_ne_zero).rpow_const (Or.inr (I.pos hr).le)).eventually
      (gt_mem_nhds (by simpa using hv))
  obtain ⟨z,zp,zo,zr⟩ := near_one p hp
  obtain ⟨d,rfl⟩ := melt_lift zo.le
  rw [norm_melt] at zp zo zr
  have dz : d.val ≠ 0 := norm_pos_iff.mp zp
  refine ⟨d,B.teich p I d.val⁻¹,zp,zo,?_,?_⟩
  · change _ * B.teich p I d.val = _
    rw [← B.teich_mul _ _ (fun h => (hi h).elim) (fun _ => d.property),
      inv_mul_cancel₀ dz,B.teich_one]
  refine (B.norm_le_iff ..).mpr fun s hs => ?_
  rw [B.gauss_teich hs _ (fun h => (hi h).elim),norm_inv]
  exact (Real.rpow_le_rpow_of_exponent_le
    ((one_lt_inv₀ zp).mpr zo).le ((b s hs).2 hi)).trans zr.le

variable [Estimates]

lemma ice_error (x y : Snow p) :
    ‖ice I (x+y) - (ice I x + ice I y)‖ ≤ err p :=
  (norm_sub_teich_add_le x.val y.val (fun _ => x.property) (fun _ => y.property)).trans
    (mul_le_of_le_one_right (err_pos p).le (max_le (ice_le I x) (ice_le I y)))

lemma ice_sums {ι : Type*} (s : Finset ι) (x : ι → Snow p) :
    ‖ice I (∑ i ∈ s, x i) - ∑ i ∈ s, ice I (x i)‖ ≤ err p :=
  sums_error (ice I) (map_zero _) (err_pos p).le (ice_error I) s x

variable (p) in
lemma ice_gap {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) :
    ∃ t : ℝ, err p ≤ t ∧ t < 1 ∧ ∀ x y : Snow p, ‖x-y‖ ≤ r → ‖ice I x - ice I y‖ ≤ t := by
  obtain ⟨a,ha,b⟩ := ice_decay p I
  refine ⟨_,le_max_left ..,max_lt (err_small p) (Real.rpow_lt_one r0 r1 ha),
    fun x y h => ?_⟩
  have d := ice_error I (x-y) y
  rw [sub_add_cancel, add_comm, ← sub_sub] at d
  simpa using NA.add_le (le_max_of_le_left d) (le_max_of_le_right
    ((b _).trans (Real.rpow_le_rpow (norm_nonneg _) h ha.le)))

end OAI.NumberTheory.Langlands.Near
