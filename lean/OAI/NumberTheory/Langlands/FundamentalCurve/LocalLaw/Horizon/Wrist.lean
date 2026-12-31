module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.BadgeSpan
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Wave
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Rigidity from Q
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Wrist

variable {J : Wheel G V} {Q : LieAlg G →ₗ[ℝ] LieAlg G}

private lemma arm_flat (t : Badge J) {x} (h : Q x = 0) :
    t.arm Q x = t.fee • x := by
  simp [Badge.arm_apply,h]

variable [IsCompactLie G] [LieAlgebra.IsSimple ℝ (LieAlg G)]

private lemma combo (W : Wrist J Q) (n : J ≠ 0) (x) :
    ∃ L : LieAlg G →ₗ[ℝ] LieAlg G,
      (∀ y, Q y = 0 → L y = 0) ∧
      ∀ s : Badge J, Q (s.arm Q x) = L s.tip + Q ⁅x,s.tip⁆ := by
  induction x using badge_induction n with
  | tip t =>
    refine ⟨Q.comp (t.arm Q),fun y h => by simp [arm_flat t h,h],fun s => ?_⟩
    have e := W.twist t s
    rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add] at e
    rw [e,add_comm]
    rfl
  | zero => exact ⟨0,fun _ _ => rfl,fun _ => by simp⟩
  | add u v hu hv =>
    obtain ⟨L,a,b⟩ := hu
    obtain ⟨M,c,d⟩ := hv
    refine ⟨L+M,fun y h => by rw [LinearMap.add_apply,a y h,c y h,add_zero],fun s => ?_⟩
    rw [map_add,map_add,b,d,add_lie,map_add,LinearMap.add_apply]
    abel
  | smul r u hu =>
    obtain ⟨L,a,b⟩ := hu
    refine ⟨r • L,fun y h => by rw [LinearMap.smul_apply,a y h,smul_zero],fun s => ?_⟩
    rw [map_smul, map_smul,b,smul_lie,map_smul,smul_add,LinearMap.smul_apply]

lemma bracket (W : Wrist J Q) (n : J ≠ 0)
    {x y} (hx : Q x = 0) (hy : Q y = 0) : Q ⁅x,y⁆ = 0 := by
  obtain ⟨L,a,b⟩ := W.combo n x
  have e : -L = Q.comp (LieAlgebra.ad ℝ _ x) := by
    refine badge_ext n (fun t => ?_)
    have g := b t
    rw [arm_flat t hx,map_smul,hx,smul_zero] at g
    exact neg_eq_of_add_eq_zero_right g.symm
  have := DFunLike.congr_fun e.symm y
  exact this.trans (by rw [LinearMap.neg_apply,a y hy,neg_zero])

lemma no_tip (W : Wrist J Q) (n : J ≠ 0) (t : Badge J) (h : t.tip = 0) (x) :
    Q (t.arm Q x) = 0 := by
  obtain ⟨L,_,b⟩ := W.combo n x
  rw [b,h,map_zero,lie_zero,map_zero,add_zero]

private lemma halt (W : Wrist J Q) (n : J ≠ 0) (a : Angular J)
    (g : G) (v : V) (x) :
    Q (⟪v,v⟫ • x + aim (yaw J g) v (J (Ad g (Q x)) v)) = 0 := by
  refine W.no_tip n ⟨g,v,v⟩ ?_ x
  change aim (yaw J g) v v = 0
  refine ext_inner_left ℝ (fun y => ?_)
  rw [aim_inner,inner_zero_right]
  change ⟪v,J (Ad g y) v⟫ = 0
  have := a.skew (Ad g y) v v
  rw [real_inner_comm v (J _ v)] at this
  linarith

lemma clifford (W : Wrist J Q) (n : J ≠ 0) (a : Angular J) (x) (g : G) :
    J (Ad g (Q x)) * J (Ad g (Q x)) = (-⟪Q x,x⟫) • 1 := by
  let y := Ad g (Q x)
  have e v : ⟪v,J y (J y v)⟫ + ⟪Q x,x⟫ * ⟪v,v⟫ = 0 := by
    have h := W.halt n a g v x
    have k := congrArg (fun z => ⟪x,z⟫) h
    beta_reduce at k
    rw [← W.sym,inner_add_right,real_inner_smul_right,aim_inner,inner_zero_right,
      mul_comm, add_comm] at k
    exact k
  refine ContinuousLinearMap.ext (fun v => ext_inner_left ℝ (fun w => ?_))
  change ⟪w,J y (J y v)⟫ = ⟪w,(-⟪Q x,x⟫) • v⟫
  have k := e (v+w)
  simp only [map_add, inner_add_left,inner_add_right] at k
  rw [real_inner_comm (J y (J y w)) v,a.skew,a.skew,neg_neg,
    real_inner_comm w v] at k
  rw [real_inner_smul_right]
  linear_combination (k - e v - e w) / 2

omit [LieAlgebra.IsSimple ℝ (LieAlg G)] in
private lemma tr_arm (W : Wrist J Q) (a : Angular J)
    (v : V) (hv : ‖v‖ = 1) :
    LinearMap.trace ℝ _ ((Badge.mk 1 v v : Badge J).arm Q) =
      finrank ℝ (LieAlg G) - (2 : ℝ) := by
  rw [LinearMap.trace_eq_sum_inner _ (axes G)]
  have k i :
      ⟪axes G i,(Badge.mk 1 v v : Badge J).arm Q (axes G i)⟫ =
      1 - ∑ j, ⟪J (axes G i) v, J (axes G j) v⟫ * ⟪Q (axes G i),axes G j⟫ := by
    rw [Badge.arm_apply,Badge.fee,Badge.wheel]
    change ⟪_,⟪v,v⟫ • _ + aim (yaw J 1) _ ((yaw J 1) _ _)⟫ = _
    rw [real_inner_self_eq_norm_sq,hv,one_pow,one_smul,yaw_one,inner_add_right,
      real_inner_self_eq_norm_sq,(axes G).orthonormal.1,one_pow,aim_inner,
      ← neg_eq_iff_eq_neg.mpr (a.skew _ _ _), ← sub_eq_add_neg]
    congr 1
    conv_lhs => rw [← (axes G).sum_repr' (Q (axes G i)), map_sum,sum_apply,inner_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [map_smul,smul_apply,real_inner_smul_right,
        real_inner_comm (Q (axes G i)) (axes G j), mul_comm])
  simp_rw [k]
  rw [Finset.sum_sub_distrib,W.charge,hv]
  simp [oidx]

lemma kernel_rank (W : Wrist J Q) (n : J ≠ 0) (a : Angular J)
    (v : V) (hv : ‖v‖ = 1) :
    finrank ℝ (LinearMap.ker Q) + 2 = finrank ℝ (LieAlg G) := by
  let t : Badge J := ⟨1,v,v⟩
  let U := LinearMap.ker Q
  let L := (t.arm Q).codRestrict U (fun x => W.halt n a 1 v x)
  have e : L.comp U.subtype = LinearMap.id := by
    refine LinearMap.ext (fun x => Subtype.ext ?_)
    change t.arm Q x.val = _
    rw [arm_flat t x.property]
    change ⟪v,v⟫ • _ = _
    rw [real_inner_self_eq_norm_sq,hv,one_pow,one_smul]
    rfl
  have k := tr_arm W a v hv
  have i : t.arm Q = U.subtype.comp L := LinearMap.ext (fun _ => rfl)
  change LinearMap.trace ℝ _ (t.arm Q) = _ at k
  rw [i, LinearMap.trace_comp_comm', e, LinearMap.trace_id] at k
  exact_mod_cast eq_sub_iff_add_eq.mp k

lemma good_dir (W : Wrist J Q) (n : J ≠ 0) (a : Angular J)
    (v : V) (hv : ‖v‖ = 1) :
    ∃ x, 0 < ⟪Q x,x⟫ := by
  have h : Q ≠ 0 := by
    rintro rfl
    have := W.charge v
    simp [hv] at this
  obtain ⟨x,hx⟩ := not_forall.mp (mt W.sym.inner_map_self_eq_zero.mp h)
  refine ⟨x,lt_of_le_of_ne ?_ (Ne.symm hx)⟩
  have e : ⟪J (Q x) v,J (Q x) v⟫ = ⟪Q x,x⟫ := by
    have k := W.clifford n a x 1
    rw [Ad_one] at k
    rw [a.skew]
    change -⟪v,(J (Q x) * J (Q x)) v⟫ = _
    rw [k, smul_apply,one_apply_eq_self, real_inner_smul_right,
      real_inner_self_eq_norm_sq,hv,one_pow,mul_one,neg_neg]
  rw [← e, real_inner_self_eq_norm_sq]
  positivity

end Wrist

lemma Wrist.rigid (r : AngularReal) (P : Factor) {Q} (W : Wrist P.j Q) : P.Rigid := by
  obtain ⟨z,n⟩ := exists_ne (0 : P.V)
  let v := ‖z‖⁻¹ • z
  have hv : ‖v‖ = 1 := by simp [v,norm_smul, n]
  obtain ⟨x,h⟩ := W.good_dir P.ne_zero P.angular v hv
  let U : LieSubalgebra ℝ (LieAlg P.A) :=
    ⟨LinearMap.ker Q, fun {a b} => W.bracket P.ne_zero⟩
  have ne : Q x ≠ 0 := by intro e; rw [e,inner_zero_left] at h; exact lt_irrefl _ h
  obtain ⟨s,k⟩ := r P.A P.V P.j P.angular ⟨U,W.kernel_rank P.ne_zero P.angular v hv⟩
    ⟨Q x,_,ne,h,W.clifford P.ne_zero P.angular x⟩
  exact ⟨s,fun X => k X (P.d X) (P.nonneg X)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
