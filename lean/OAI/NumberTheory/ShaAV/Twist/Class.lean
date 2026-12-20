module

public import OAI.NumberTheory.ShaAV.Twist.Field
public import OAI.NumberTheory.ShaAV.Twist.Ops

/-!
# Twist classes and period

The period divides every finite orbit size, by tracing. Also restrict the action
to automorphisms over a number field: relative orbit size multiplied by absolute
field degree bounds full orbit size.

Adapted from `ShaFiniteness.Descent.Class`, `ShaFiniteness.Twist.Hard`.
-/

@[expose] public section
noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module

variable {F K : Amb} {X : Type*} [AddCommGroup X]

namespace GAction

variable (A : GAction F X)

lemma boundary_apply (x : X) (g) : A.boundary x g = A.act g x - x := rfl

lemma mkClass_eq_zero (a : fixer F → X) :
    A.mkClass a = 0 ↔ ∃ x, A.boundary x = a :=
  QuotientAddGroup.eq_zero_iff _

lemma mkClass_boundary (x : X) : A.mkClass (A.boundary x) = 0 :=
  (A.mkClass_eq_zero _).mpr ⟨x,rfl⟩

end GAction

namespace Twist

variable {A : GAction F X} (T : Twist A) {x : X} {n : ℕ}

lemma toClass_eq_iff (U : Twist A) :
    T.toClass = U.toClass ↔ ∃ x, A.boundary x = T.coc - U.coc := by
  rw [← sub_eq_zero, toClass, toClass, ← map_sub, A.mkClass_eq_zero]

lemma period_dvd_iff :
    T.period ∣ n ↔ ∃ x, ∀ g, n • T.coc g = A.act g x - x := by
  rw [period, addOrderOf_dvd_iff_nsmul_eq_zero, toClass, ← map_nsmul, A.mkClass_eq_zero]
  refine exists_congr fun x => ?_
  rw [eq_comm, funext_iff]
  rfl

lemma Killed.dvd {T : Twist A} (k : T.Killed n) : T.period ∣ n :=
  T.period_dvd_iff.mpr ⟨0, fun g => by rw [k, A.act_zero, sub_zero]⟩

lemma period_dvd_orbit (h : (T.orbit F x).Finite) :
    T.period ∣ (T.orbit F x).ncard := by
  have mem (g : fixer F) (y) (hy : y ∈ h.toFinset) : T.act g y ∈ h.toFinset :=
    h.mem_toFinset.mpr (T.act_mem_orbit g g.property (h.mem_toFinset.mp hy))
  rw [← h.coe_toFinset, Set.ncard_coe_finset, T.period_dvd_iff]
  refine ⟨-∑ y ∈ h.toFinset, y, fun g => ?_⟩
  have e : ∑ y ∈ h.toFinset, T.act g y = ∑ y ∈ h.toFinset, y :=
    Finset.sum_bij _ (mem g) (fun _ _ _ _ hxy => T.act_injective g hxy)
      (fun y hy => ⟨_, mem g⁻¹ y hy, T.act_act_inv ..⟩) (fun _ _ => rfl)
  simp only [T.act_apply, Finset.sum_add_distrib, Finset.sum_const] at e
  rw [A.act_neg, neg_sub_neg, eq_sub_iff_add_eq, ← A.actHom_apply, map_sum]
  exact e

lemma period_pos : 0 < T.period := by
  have h := T.smooth_zero.finite_orbit F
  exact Nat.pos_of_dvd_of_pos (T.period_dvd_orbit h) (T.card_orbit_pos h)

lemma period_le_orbit (h : (T.orbit F x).Finite) :
    T.period ≤ (T.orbit F x).ncard :=
  Nat.le_of_dvd (T.card_orbit_pos h) (T.period_dvd_orbit h)

lemma period_le_finrank [NumberField K] (h : T.Defined K x) :
    T.period ≤ finrank ℚ K :=
  (T.period_le_orbit (h.smooth.finite_orbit F)).trans (h.card_orbit_le F)

lemma hard {r : ℝ} (h : r ≤ T.period) : T.Hard r := by
  intro x S horb
  have sub : T.orbit F x ⊆ (S : Set X) := by
    rintro _ ⟨g, _, rfl⟩
    exact horb g
  have fin := S.finite_toSet.subset sub
  apply h.trans
  rw [Nat.cast_le, ← Set.ncard_coe_finset]
  exact (T.period_le_orbit fin).trans (Set.ncard_le_ncard sub S.finite_toSet)

lemma Hard.mono {T : Twist A} {r r' : ℝ} (h : T.Hard r) (hr : r' ≤ r) : T.Hard r' :=
  fun x S hx => hr.trans (h x S hx)

lemma toClass_shift (x hx) : (T.shift x hx).toClass = T.toClass := by
  rw [toClass, shift_coc, map_sub, A.mkClass_boundary, sub_zero, toClass]

lemma scale_toClass (n : ℤ) : (T.scale n).toClass = n • T.toClass := by
  have : (T.scale n).coc = n • T.coc := funext (T.scale_coc n)
  rw [toClass, this, map_zsmul, toClass]

lemma scale_period (n : ℤ) :
    (T.scale n).period = T.period / T.period.gcd n.natAbs := by
  have ht : IsOfFinAddOrder T.toClass := addOrderOf_pos_iff.mp T.period_pos
  unfold period
  rw [scale_toClass, ← ht.addOrderOf_nsmul, ← natCast_zsmul T.toClass, Int.natCast_natAbs]
  rcases abs_choice n with h|h
  · rw [h]
  · rw [h, neg_smul, addOrderOf_neg]

lemma period_le_scale {n : ℤ} (hn : n ≠ 0) :
    T.period ≤ n.natAbs * (T.scale n).period := by
  rw [scale_period]
  have : T.period.gcd n.natAbs ≤ n.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Nat.gcd_dvd_right ..)
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left T.period n.natAbs)).symm.le.trans
    (Nat.mul_le_mul_right _ this)

end Twist

/-- A small set of automorphisms representing all cosets over the extension. -/
lemma exists_reps (F K : Amb) [NumberField K] :
    ∃ R : Finset (fixer F), R.card ≤ finrank ℚ K ∧
      ∀ g : fixer F, ∃ r ∈ R, Fixes (r⁻¹ * g).val K := by
  classical
  let f (g : fixer F) := embC K g.val
  refine ⟨Finset.univ.image (Function.invFun f), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, AlgHom.card]
  · intro g
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (f g)),
      embC_eq.mp (Function.invFun_eq (f := f) ⟨g,rfl⟩)⟩

namespace Twist

variable {A : GAction F X} {r : ℝ}

lemma Hard.le_mul_card {T : Twist A} (hard : T.Hard r)
    (K : Amb) [NumberField K] (S : Finset X) (x : X)
    (h : ∀ g : fixer F, Fixes g.val K → T.act g x ∈ S) :
    r ≤ (finrank ℚ K : ℝ) * S.card := by
  classical
  obtain ⟨R, hc, hf⟩ := exists_reps F K
  refine (hard x ((R ×ˢ S).image (fun z => T.act z.1 z.2)) (fun g => ?_)).trans ?_
  · obtain ⟨r, hr, hg⟩ := hf g
    exact Finset.mem_image.mpr ⟨(r,_), Finset.mem_product.mpr ⟨hr, h _ hg⟩,
      by dsimp; rw [← T.act_mul, mul_inv_cancel_left]⟩
  · rw [← Nat.cast_mul, Nat.cast_le]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul_right _ hc

lemma not_hard (T : Twist A) (K : Amb) [NumberField K] (S : Finset X) (x : X)
    (h : ∀ g : fixer F, Fixes g.val K → T.act g x ∈ S)
    (hr : (finrank ℚ K : ℝ) * S.card < r) :
    ¬ T.Hard r :=
  fun hard => hr.not_ge (hard.le_mul_card K S x h)

end Twist

end SAV
