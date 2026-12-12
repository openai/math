module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupSpec
public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupGalois
import OAI.NumberTheory.Transcendence.Groups.Velocity.Lie
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Fields.Core
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action


noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix Arith.Local Filter
open scoped ComplexConjugate


open IntermediateField Cardinal

variable {ι : Type}

def derTest (x : ι → ℂ) : CDer →ₗ[ℂ] (ι → ℂ) where
  toFun D i := D (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma derTest_surj (x : ι → ℂ) (h : AlgebraicIndependent qbar x) :
    Function.Surjective (derTest x) := by
  intro y
  obtain ⟨D,hD⟩ := FieldDerivation.derivation_of_independent h y
  exact ⟨D.restrictScalars ℚ, funext hD⟩

lemma degree_derTest [Finite ι] (x : ι → ℂ) :
    Algebra.trdeg qbar (adjoin qbar (Set.range x)) =
      Module.finrank ℂ (derTest x).range := by
  obtain ⟨b,h⟩ := (AlgebraicIndependent.matroid qbar ℂ).exists_isBasis (Set.range x)
  have := ((Set.finite_range x).subset h.subset).fintype
  have sur := derTest_surj _ (matroid_indep.mp h.indep)
  have ker : (derTest x).ker = (derTest (Subtype.val : b → ℂ)).ker := by
    ext D
    change (fun i => D (x i)) = 0 ↔ (fun i : b => D i.val) = 0
    simp only [funext_iff,Pi.zero_apply,Subtype.forall]
    constructor
    · intro hz a ha
      obtain ⟨i,rfl⟩ := h.subset ha
      exact hz i
    · intro hz i
      have sub := h.subset_closure
      rw [matroid_closure] at sub
      let d : Derivation qbar ℂ ℂ := D.over (fun a => D.eq_zero_qbar a.prop)
      change d (x i) = 0
      exact FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
        (mem_acl.mp (sub (Set.mem_range_self i))) hz
  rw [trdeg_adjoin_eq_cRk, ← h.cardinalMk_eq_cRk,
    ← (derTest x).quotKerEquivRange.finrank_eq, ker,
    LinearMap.quotKerEquivOfSurjective _ sur |>.finrank_eq]
  simp

variable {J : Joint}

def dv (J : Joint) : CDer →ₗ[ℂ] J.Lie :=
  (tangentLie J.G).symm.toLinearMap.comp
    (J.X.velocity.codRestrict (lieOf J.G) (J.cmp.generic.velocity_mem bot_le))

lemma dv_mat (D : CDer) : tangentMat _ (dv J D) = J.X.velocity D :=
  tangentMat_tangentLie_symm _

lemma dv_surj (J : Joint) : Function.Surjective (dv J) := by
  intro X
  obtain ⟨D,h⟩ := J.cmp.generic.exists_velocity (tangentMat_mem_lieOf X)
  exact ⟨D, tangentMat_injective _ ((dv_mat D).trans h)⟩

lemma deriv_mul {m n p : Type} [Fintype n] (D : CDer)
    (a : Matrix m n ℂ) (b : Matrix n p ℂ) :
    (a*b).map D = a * b.map D + a.map D * b := by
  ext
  simp [mul_apply,D.leibniz,smul_eq_mul,Finset.sum_add_distrib,mul_comm]

lemma deriv_rat {m n : Type} (D : CDer)
    {b : Matrix m n ℂ} (h : IsRationalPoint qbar b) : b.map D = 0 := by
  ext i j
  obtain ⟨x,e⟩ := isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp h i j)
  exact D.eq_zero_qbar (show b i j ∈ qbar by rw [← e]; exact x.prop)

lemma frame_der {n : Type} [DecidableEq n] [Fintype n] {R : Rep J n}
    {P : GL n ℂ} (fr : HasFrame R P) (D : CDer) :
    P.val.map D = P.val * R.L (dv J D) := by
  obtain ⟨b,d,bq,dq,bi,p,e⟩ := fr
  have di : Function.Injective d.mulVec := by
    simpa [p,Matrix.mul_assoc] using minj_mul (minj_mul (minj_gl J.X.P) bi) (minj_gl P⁻¹)
  have sq (X : J.Lie) : tangentMat _ X * b = b * R.L X := by
    let l : Matrix n n ℂ →ₗ[ℂ] _ :=
      ⟨⟨(b * ·),fun _ _ => Matrix.mul_add ..⟩, fun _ _ => Matrix.mul_smul ..⟩
    let r : Matrix J.idx J.idx ℂ →ₗ[ℂ] _ :=
      ⟨⟨(· * b),fun _ _ => Matrix.add_mul ..⟩, fun _ _ => Matrix.smul_mul ..⟩
    exact (X.deriv_map regular_subtype_val.units_val.vMatrix r).symm.trans
      ((X.deriv_congr e).trans (X.deriv_map R.reg.vMatrix l))
  have eq := congrArg (fun a => a.map D) p
  rw [deriv_mul,deriv_mul,deriv_rat D bq,deriv_rat D dq,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero] at eq
  apply mat_cancel_left di
  rw [← eq, ← J.X.P_mul_velocity, ← dv_mat, Matrix.mul_assoc, sq,
    ← Matrix.mul_assoc,p,Matrix.mul_assoc]

lemma d_tpi (T : TateRep J) (D : CDer) : D tpi = tpi * T.lam (dv J D) := by
  rw [← T.period,T.lam_apply]
  change T.p.val.map D () () = _
  rw [frame_der T.frame]; simp [mul_apply]

lemma d_det {f : Form} {P : G2} (E : External J f P) (D : CDer) :
    D P.val.det = P.val.det * (E.L (dv J D)).trace := by
  have e (i j) : D (P.val i j) = _ := congrFun (congrFun (frame_der E.frame D) i) j
  rw [det_fin_two,map_sub,D.leibniz,D.leibniz]
  simp only [e, smul_eq_mul, mul_apply, Fin.sum_univ_two, trace_fin_two]
  ring

lemma velocity_bridge : VelocityBridge where
  degree := by
    intro J T ι _ F P E
    have ker : (derTest (tuple P)).ker = ((Rank.full T E).comp (dv J)).ker := by
      ext D
      have eq (i : ι) :
          (∀ j k, D ((P i).val j k) = 0) ↔ (E i).L (dv J D) = 0 := by
        change (∀ j k, (P i).val.map D j k = (0 : Mat) j k) ↔ _
        rw [Matrix.ext_iff, frame_der (E i).frame]
        exact (P i).isUnit.mul_right_eq_zero
      change (fun i => D (tuple P i)) = 0 ↔
        (T.lam (dv J D),fun i => (E i).L (dv J D)) = (0,0)
      simp only [Prod.mk.injEq,funext_iff,Option.forall,Prod.forall,Pi.zero_apply,
        tuple,eq,d_tpi T D]
      rw [mul_eq_zero, or_iff_right tpi_ne]
    rw [degree,degree_derTest, ← (derTest _).quotKerEquivRange.finrank_eq, ker,
      (LinearMap.quotKerEquivRange _).finrank_eq,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (dv_surj J))]
  det := by
    intro J T f P E tr
    apply mem_algebraicClosure_iff.mpr
    rw [FieldDerivation.isAlgebraic_iff_deriv_zero]
    intro D
    rw [D.leibniz,d_det E,D.leibniz_pow,d_tpi T,tr]
    simp only [smul_eq_mul]
    unfold Form.w
    rw [pow_succ,Nat.add_sub_cancel]
    generalize tpi = z
    push_cast
    ring

public theorem GroupBridge.assemblyStep [Theory] [FrobeniusDensity] [KWTwo]
    (h : LevelOneTwist) : GroupBridge :=
  groupBridge h (fun M => M.regular_action) velocity_bridge.analysis

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
