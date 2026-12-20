module

public import OAI.NumberTheory.ShaFiniteness.Twist.Field

/-!
# Twists modulo coboundaries

Work entirely with cocycles. In the ambient complex model we will
want to work with cohomology classes, for example to speak of
the period of a twist. To this end we use the (larger) group of
_all functions_ on Aut(ℂ) modulo coboundaries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Twist
open OAI.NumberTheory.RankCircuits.EC

variable (E : Geo)

def boundary : Pt →+ (AutC → Pt) where
  toFun P g := E.auto g P - P
  map_zero' := funext fun g => by
    change E.auto g 0 - 0 = 0
    rw [map_zero, sub_zero]
  map_add' P Q := funext fun g => by
    change E.auto g (P + Q) - (P + Q) = (E.auto g P - P) + (E.auto g Q - Q)
    rw [map_add]
    abel

lemma boundary_apply (P : Pt) (g) : boundary E P g = E.auto g P - P := rfl

abbrev Class := (AutC → Pt) ⧸ (boundary E).range

def mkClass : (AutC → Pt) →+ Class E := QuotientAddGroup.mk' _

lemma mkClass_eq_zero (a : AutC → Pt) :
    mkClass E a = 0 ↔ ∃ P, boundary E P = a := QuotientAddGroup.eq_zero_iff _

lemma mkClass_boundary (P) : mkClass E (boundary E P) = 0 :=
  (mkClass_eq_zero ..).mpr ⟨P,rfl⟩

variable {E} (T : Twist E)

def toClass : Class E := mkClass E T.coc
abbrev period : ℕ := addOrderOf T.toClass


lemma card_orbit_pos {P : Pt} (h : (T.orbit ⊥ P).Finite) : 0 < (T.orbit ⊥ P).ncard :=
  (Set.ncard_pos h).mpr ⟨_, T.mem_orbit.mpr ⟨1,fixes_bot _,rfl⟩⟩

lemma period_dvd_orbit {P : Pt} (h : (T.orbit ⊥ P).Finite) :
    T.period ∣ (T.orbit ⊥ P).ncard := by
  have mem (g) (x) (hx : x ∈ h.toFinset) : T.twist g x ∈ h.toFinset := by
    rw [h.mem_toFinset, mem_orbit] at hx ⊢
    obtain ⟨f,_,rfl⟩ := hx
    exact ⟨g*f,fixes_bot _,T.twist_mul ..⟩
  apply addOrderOf_dvd_of_nsmul_eq_zero
  rw [← h.coe_toFinset, Set.ncard_coe_finset, toClass, ← map_nsmul, mkClass_eq_zero]
  refine ⟨-∑ x ∈ h.toFinset, x, funext fun g => ?_⟩
  have hh : ∑ x ∈ h.toFinset, T.twist g x = ∑ x ∈ h.toFinset, x :=
    Finset.sum_bij _ (mem g) (fun _ _ _ _ hxy => T.twist_injective g hxy)
      (fun y hy => ⟨_, mem g⁻¹ y hy, T.twist_twist_inv ..⟩) (fun _ _ => rfl)
  simp only [twist, Finset.sum_add_distrib, Finset.sum_const] at hh
  rw [boundary_apply, Pi.smul_apply, map_neg, neg_sub_neg, sub_eq_iff_eq_add', map_sum, hh]


lemma period_pos : 0 < T.period := by
  have h := T.finite_orbit ⊥ (Algebraic E).zero_mem
  exact Nat.pos_of_dvd_of_pos (T.period_dvd_orbit h) (T.card_orbit_pos h)

lemma hard {r : ℝ} (h : r ≤ T.period) : T.Hard r := by
  intro P S horb
  have sub : T.orbit ⊥ P ⊆ (S : Set Pt) := by
    intro x hx
    obtain ⟨g,_,rfl⟩ := T.mem_orbit.mp hx
    exact horb g
  have fin := S.finite_toSet.subset sub
  apply h.trans
  rw [Nat.cast_le, ← Set.ncard_coe_finset]
  exact (Nat.le_of_dvd (T.card_orbit_pos fin) (T.period_dvd_orbit fin)).trans
    (Set.ncard_le_ncard sub S.finite_toSet)


/-- Shift by a coboundary. -/
def shift (P : Pt) (hp : P ∈ Algebraic E) : Twist E where
  coc := T.coc - boundary E P
  coc_mul g h := by
    simp only [Pi.sub_apply, coc_mul, boundary_apply, E.auto_mul, map_sub]
    abel
  coc_alg g := (Algebraic E).sub_mem (T.coc_alg g) <|
    (Algebraic E).sub_mem ((auto_mem_algebraic g).mpr hp) hp
  smooth := by
    -- The shifted twisted zero corresponds to -P.
    obtain ⟨L,_,hl⟩ := T.exists_defined ((Algebraic E).neg_mem hp)
    refine ⟨L, inferInstance, fun g hg => ?_⟩
    have := hl g hg
    rw [twist, map_neg, neg_add_eq_sub, sub_eq_iff_eq_add, neg_add_eq_sub] at this
    rw [Pi.sub_apply, this, boundary_apply, sub_self]
  ctr e := T.ctr e + P
  cov e g := by
    rw [Pi.sub_apply, boundary_apply, map_add, ← T.cov e g]
    abel
  fix e g h := by
    rw [Pi.sub_apply, boundary_apply, map_add]
    conv_rhs => rw [← T.fix e g h]
    abel
  atInfinity := by
    obtain ⟨Q,hQ⟩ := T.atInfinity
    refine ⟨Q+P,fun g hg => ?_⟩
    rw [Pi.sub_apply, boundary_apply, map_add]
    conv_rhs => rw [← hQ g hg]
    abel

lemma toClass_shift (P) (hp) : (T.shift P hp).toClass = T.toClass := by
  change mkClass E (T.coc - boundary E P) = mkClass E T.coc
  rw [map_sub, mkClass_boundary, sub_zero]


/-- Choose a representative cocycle valued in the torsion grid. -/
lemma exists_killed (m : ℕ) [NeZero m] (h : m • T.toClass = 0) :
    ∃ U : Twist E, U.toClass = T.toClass ∧ U.Killed m := by
  rw [toClass, ← map_nsmul, mkClass_eq_zero] at h
  obtain ⟨Q,hQ⟩ := h
  let P := DivisibleBy.div Q m
  have hm : m • P = Q := DivisibleBy.div_cancel _ (NeZero.ne m)
  have hp : P ∈ Algebraic E := by
    rw [← nsmul_mem_algebraic m, hm]
    intro g hg
    rw [← sub_eq_zero, ← boundary_apply, hQ, Pi.smul_apply,
      T.defined_zero.mp T.defined_zero_alg g hg, smul_zero]
  refine ⟨T.shift P hp,T.toClass_shift P hp, fun g => ?_⟩
  change (m • (T.coc - boundary E P)) g = 0
  rw [smul_sub, ← map_nsmul, hm, hQ, sub_self, Pi.zero_apply]

/-- Multiply a twist. -/
def scale (n : ℤ) : Twist E where
  coc := n • T.coc
  coc_mul g h := by simp [coc_mul, smul_add]
  coc_alg g := (Algebraic E).zsmul_mem (T.coc_alg g) n
  smooth := by
    obtain ⟨K,hK,h⟩ := T.smooth
    exact ⟨K,hK,fun g hg => by simp [h g hg]⟩
  ctr e := n • T.ctr e
  cov e g := by simp only [map_zsmul, Pi.smul_apply, ← smul_add, T.cov]
  fix e g h := by simp only [map_zsmul, Pi.smul_apply, ← smul_add, T.fix e g h]
  atInfinity := by
    obtain ⟨P,h⟩ := T.atInfinity
    exact ⟨n • P,fun g hg => by rw [map_zsmul, Pi.smul_apply, ← smul_add, h g hg]⟩


lemma scale_coc (n) (g) : (T.scale n).coc g = n • T.coc g := rfl
lemma scale_ctr (n) {p} (e : Pad p) : (T.scale n).ctr e = n • T.ctr e := rfl
lemma scale_toClass (n) : (T.scale n).toClass = n • T.toClass := map_zsmul (mkClass E) _ _

lemma Killed.scale {T : Twist E} {m} (h : T.Killed m) (n : ℤ) : (T.scale n).Killed m :=
  fun g => by rw [scale_coc, smul_comm, h g, smul_zero]


lemma period_le_scale {n : ℤ} (hn : n ≠ 0) :
    T.period ≤ n.natAbs * (T.scale n).period := by
  apply Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hn) (period_pos _))
  apply addOrderOf_dvd_of_nsmul_eq_zero
  have h : (T.scale n).period • (T.scale n).toClass = 0 := addOrderOf_nsmul_eq_zero _
  rw [scale_toClass] at h
  rw [mul_comm, mul_smul, ← natCast_zsmul T.toClass, Int.natCast_natAbs]
  rcases abs_choice n with hh|hh
  · rwa [hh]
  rw [hh, neg_smul, neg_nsmul, h, neg_zero]

end OAI.NumberTheory.ShaFiniteness.Twist
