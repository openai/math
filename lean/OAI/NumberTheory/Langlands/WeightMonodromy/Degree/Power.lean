module

public import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Units

/-!
# Cover generator components by powers
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Subgroup (zpowers mem_zpowers)

variable {Γ : Type*} [Group Γ] [Finite Γ]

private theorem approx {Q : Type*} [Group Q] [Finite Q] (x : Q)
    {δ γ : Γ} (h : zpowers γ = zpowers δ) :
    ∃ a b : ℕ, γ ^ a = δ ∧ (x ^ a) ^ b = x := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, γ ^ a = δ :=
    mem_powers_iff_mem_zpowers.mpr (by rw [h]; exact mem_zpowers δ)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, δ ^ b = γ :=
    mem_powers_iff_mem_zpowers.mpr (by rw [← h]; exact mem_zpowers γ)
  have hab : (a : ZMod (orderOf γ)) * b = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff,
      ← pow_eq_pow_iff_modEq, pow_mul, ha, hb, pow_one]
  let m := orderOf γ * orderOf x
  have hd : orderOf γ ∣ m := dvd_mul_right ..
  have : NeZero m := ⟨mul_ne_zero (orderOf_pos γ).ne' (orderOf_pos x).ne'⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd
    ⟨a, b, hab, (mul_comm ..).trans hab⟩
  refine ⟨u.val.val, u⁻¹.val.val, ?_, ?_⟩
  · rw [← ha, pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff]
    have hz := congrArg Units.val hu
    rw [ZMod.unitsMap_def] at hz
    change ZMod.castHom hd _ (u.val) = (a : ZMod _) at hz
    rw [← ZMod.natCast_zmod_val u.val, map_natCast] at hz
    exact hz
  · rw [← pow_mul]
    refine Eq.trans ?_ (pow_one x)
    rw [pow_eq_pow_iff_modEq]
    apply Nat.ModEq.of_dvd (show orderOf x ∣ m from dvd_mul_left ..)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, Nat.cast_one]
    exact u.mul_inv

/-- An element in a component generating the same cyclic group lies in the closure
of powers from our chosen generator. -/
theorem generator_mem_closure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (π : G →* Γ) (δ : Γ) (x : G) (h : zpowers (π x) = zpowers δ) :
    x ∈ closure {y | ∃ (z : G) (b : ℕ), π z = δ ∧ z ^ b = y} := by
  rw [mem_closure_iff]
  intro U hU hx
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (continuous_const (y := x) |>.mul continuous_id')) (by simpa)
  let q := QuotientGroup.mk' N.toSubgroup
  obtain ⟨a, b, ha, hb⟩ := approx (q x) h
  refine ⟨(x ^ a) ^ b, ?_, _, b, (map_pow ..).trans ha, rfl⟩
  have hq : q x = q ((x ^ a) ^ b) := by rw [map_pow, map_pow, hb]
  have hu : x * (x⁻¹ * (x ^ a) ^ b) ∈ U := hN (QuotientGroup.eq.mp hq)
  rwa [mul_inv_cancel_left] at hu
