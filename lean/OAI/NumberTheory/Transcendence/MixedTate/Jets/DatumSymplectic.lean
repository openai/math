module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumCentral
import OAI.NumberTheory.Transcendence.Groups.Structure.Reductive
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import Mathlib.Analysis.Matrix.Order
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rational
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import OAI.NumberTheory.Transcendence.Exponential.CM.PosDef
import Mathlib.Tactic.Module

/-!
# Symplectic groups and Hodge maps

The symplectic Hodge morphism, automatic reductivity and the match restriction lemma.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups Matrix Set
open Exponential.Siegel hiding DefinedOver
open scoped Matrix.Norms.Elementwise commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
  {K : Subgroup (GL l ℂ)} {x y : HMap n} {g : ℕ}

variable {τ : Mat g} {T : Matrix n n ℂ}
open Complex (I)

/-! ## Similitudes -/

def Sim (B : Matrix n n ℂ) (a : GL n ℂ) (c : ℂˣ) : Prop :=
  a.valᵀ * B * a.val = (c : ℂ) • B

namespace Sim
variable {B : Matrix n n ℂ} {a b : GL n ℂ} {c d : ℂˣ}

lemma one (B : Matrix n n ℂ) : Sim B 1 1 := by simp [Sim]

lemma mul (ha : Sim B a c) (hb : Sim B b d) : Sim B (a * b) (c * d) := by
  unfold Sim
  rw [Units.val_mul, transpose_mul, mul_assoc _ _ B, mul_assoc,
    ← mul_assoc _ a.val, ha, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hb,
    smul_smul, Units.val_mul]

lemma inv (ha : Sim B a c) : Sim B a⁻¹ c⁻¹ := by
  have := congrArg (fun X => ((a⁻¹).val)ᵀ * X * (a⁻¹).val) ha
  unfold Sim
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one, one_mul,
    mul_assoc, Units.mul_inv, mul_one, mul_smul_comm, smul_mul_assoc] at this
  rw [Units.val_inv_eq_inv_val, eq_inv_smul_iff₀ c.ne_zero]
  exact this.symm

lemma comm (ha : Sim B a c) (hb : Sim B b d) : Sim B ⁅a,b⁆ 1 := by
  rw [← commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm c d)]
  exact ((ha.mul hb).mul ha.inv).mul hb.inv

lemma span : (∃ c, Sim B a c) ↔ a.valᵀ * B * a.val ∈ ℂ ∙ B := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,hc⟩; exact ⟨_,hc.symm⟩
  rintro ⟨c,h⟩
  by_cases hc : c = 0
  · have := congrArg (fun X => ((a⁻¹).val)ᵀ * X * (a⁻¹).val) h
    rw [hc, zero_smul, mul_zero, zero_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul,
      Units.mul_inv, transpose_one, one_mul, mul_assoc, Units.mul_inv, mul_one] at this
    exact ⟨1, by simp [Sim, ←this]⟩
  · exact ⟨Units.mk0 c hc,h.symm⟩

end Sim

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma twist_smul_matrix (σ : GalC) (c : ℂ) (A : Matrix m n ℂ) :
    twist σ (c • A) = σ c • twist σ A := by
  ext; exact map_mul σ c _
lemma Sim.twist_map {B : Matrix n n ℂ} {a : GL n ℂ} {c : ℂˣ}
    (h : Sim B a c) (σ : GalC) : Sim (twist σ B) (twist σ a) (twist σ c) := by
  have := congrArg (twist σ) h
  rw [twist_mul, twist_mul, twist_matrix_transpose, twist_smul_matrix] at this
  exact this

def gsp (g : ℕ) : Subgroup (GL (Idx g) ℂ) where
  carrier := {a | IsGSp a}
  one_mem' := ⟨_,Sim.one _⟩
  mul_mem' := by rintro _ _ ⟨_,ha⟩ ⟨_,hb⟩; exact ⟨_,Sim.mul ha hb⟩
  inv_mem' := by rintro _ ⟨_,ha⟩; exact ⟨_,Sim.inv ha⟩

lemma closed_gsp (g : ℕ) : ZClosed (gsp g : Set (GL (Idx g) ℂ)) := by
  let B := J (Fin g) ℂ
  change ZClosed {a | ∃ c, Sim B a c}
  simp_rw [Sim.span]
  exact (vRegular_matrix.mpr ((regular_units_val.matrix_transpose.matrix_mul regular_const).matrix_mul
    regular_units_val)).zClosed_mem _

omit [Fintype n] in
lemma twist_J (σ : GalC) : twist σ (J n ℂ) = J n ℂ := map_J _ σ

lemma rational_gsp (g : ℕ) : DefinedOver ℚ (gsp g : Set (GL (Idx g) ℂ)) := by
  rintro σ _ _ ⟨c,h⟩
  exact ⟨twist σ c,by simpa only [twist_J, Sim] using Sim.twist_map h σ⟩

lemma gsp_der {L : Subgroup (GL (Idx g) ℂ)} (h : L ≤ gsp g) {a} (ha : a ∈ ⁅L,L⁆) :
    a.valᵀ * J (Fin g) ℂ * a.val = J (Fin g) ℂ := by
  let K : Subgroup (GL (Idx g) ℂ) :=
    { carrier := {x | Sim (J (Fin g) ℂ) x 1}
      one_mem' := Sim.one _
      mul_mem' := fun hx hy => by simpa using Sim.mul hx hy
      inv_mem' := fun hx => by simpa using Sim.inv hx }
  have hle : ⁅L,L⁆ ≤ K := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    obtain ⟨_,hx⟩ := h hx
    obtain ⟨_,hy⟩ := h hy
    exact Sim.comm hx hy
  simpa [Sim] using (show Sim _ _ _ from hle ha)

lemma SymGroup.le_gsp {L : Subgroup (GL (Idx g) ℂ)} (h : SymGroup L τ) : L ≤ gsp g :=
  fun _ => h.sim _

/-! ## Hodge matrix -/

namespace HMatrix

omit [Fintype n] in
lemma diag (T : Matrix n n ℂ) (s : ℂˣ) : hMatrix T (s,s) = (s : ℂ) • 1 := by
  simp [hMatrix]

omit [Fintype n] in
lemma one (T : Matrix n n ℂ) : hMatrix T 1 = 1 := by change hMatrix T (1,1) = _; simpa using diag T 1

omit [Fintype n] in
lemma I_eval (T : Matrix n n ℂ) : hMatrix T deligneI = T := by
  simp [hMatrix, deligneI, ← two_mul]

lemma mul (h : T * T = -1) (s t : Deligne) :
    hMatrix T (s * t) = hMatrix T s * hMatrix T t := by
  simp only [hMatrix,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h,mul_one,one_mul,
    Prod.fst_mul,Prod.snd_mul,Units.val_mul]
  match_scalars <;> field_simp <;> ring_nf
  simp [Complex.I_sq]
  ring

lemma adjoint (h : T * T = -1) {B : Matrix n n ℂ} (had : Tᵀ * B = -(B * T)) (s) :
    (hMatrix T s)ᵀ * B * hMatrix T s = ((s.1 : ℂ) * s.2) • B := by
  simp only [hMatrix,transpose_add,transpose_smul,transpose_one,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,one_mul,mul_one,had,neg_mul,mul_assoc,h,mul_neg]
  match_scalars <;> field_simp <;> ring_nf
  simp [Complex.I_sq]
  ring

lemma unit (h : T * T = -1) (s) : IsUnit (hMatrix T s) :=
  ⟨⟨hMatrix T s,hMatrix T s⁻¹,by rw [← mul h,mul_inv_cancel,one],
    by rw [← mul h,inv_mul_cancel,one]⟩,rfl⟩

lemma conj (T : Matrix n n ℂ) (a : GL n ℂ) (s) :
    a.val * hMatrix T s * (a⁻¹).val = hMatrix (a.val * T * (a⁻¹).val) s := by
  simp [hMatrix,mul_add,add_mul]

lemma cc_eval (T : Matrix n n ℂ) (s) :
    hMatrix (twist cc T) (twist cc s.swap) = twist cc (hMatrix T s) := by
  simp only [hMatrix,twist_add,twist_smul_matrix,twist_one,map_div₀,map_add,map_mul,map_sub,
    map_ofNat]
  change ((cc s.2.val + cc s.1.val) / _) • _ + ((cc s.2.val - cc s.1.val) / _) • _ = _
  rw [show cc I = -I from Complex.conj_I, add_comm (cc _), mul_neg, div_neg,
    ← neg_div, neg_sub]

omit [Fintype n] in
lemma regular (T : Matrix n n ℂ) : Regular (hMatrix T) := by
  unfold hMatrix
  simp only [div_eq_mul_inv]
  exact (((regular_fst.units_val.add regular_snd.units_val).mul regular_const).smul
    regular_const).add (((regular_fst.units_val.sub regular_snd.units_val).mul
    regular_const).smul regular_const)

end HMatrix

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma cc_cx (X : Matrix m n ℝ) : twist cc (cx X) = cx X := by
  ext; exact Complex.conj_ofReal _

lemma cx_sq {X : Matrix n n ℝ} (h : X * X = -1) : cx X * cx X = -1 := by
  rw [← cx_mul,h,cx_neg,cx_one]

lemma cx_InfSp {X : EndMat g} (h : InfSp X) :
    (cx X)ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * cx X) := by
  unfold InfSp Matrix.IsSymm at h
  rw [transpose_mul,J_transpose,mul_neg,neg_eq_iff_eq_neg] at h
  rw [← cx_J, ← cx_transpose, ← cx_mul, h,cx_neg,cx_mul]

lemma symH_val (h : IsSiegel τ) (s) : (symH τ s).val = hMatrix (cx (C τ)) s := by
  simp [symH,HMatrix.unit (cx_sq h.valid.1)]

lemma symH_I (h : IsSiegel τ) : (symH τ deligneI).val = cx (C τ) := by
  rw [symH_val h,HMatrix.I_eval]

lemma symH_hodge (h : IsSiegel τ) : HodgeMap (gsp g) (symH τ) := by
  have h1 : symH τ 1 = 1 := Units.ext (by rw [symH_val h,HMatrix.one,Units.val_one])
  have hm (s t) : symH τ (s * t) = symH τ s * symH τ t :=
    Units.ext (by rw [Units.val_mul]; simp_rw [symH_val h]; exact HMatrix.mul (cx_sq h.valid.1) s t)
  refine ⟨?_,h1,hm,?_,?_⟩
  · intro s
    refine ⟨s.1 * s.2,?_⟩
    rw [symH_val h,Units.val_mul]
    exact HMatrix.adjoint (cx_sq h.valid.1) (cx_InfSp h.infSp) s
  · rw [regular_units_iff]
    have hi (s) : (symH τ s)⁻¹ = symH τ s⁻¹ := inv_eq_of_mul_eq_one_right (by rw [←hm]; simp [h1])
    simp_rw [hi,symH_val h]
    exact ⟨HMatrix.regular _,(HMatrix.regular _).comp regular_inv⟩
  · intro s
    apply Units.ext
    change _ = twist cc (symH τ s).val
    simp_rw [symH_val h, ← HMatrix.cc_eval,cc_cx]

variable {L : Subgroup (GL (Idx g) ℂ)}

lemma SymGroup.hodge (h : SymGroup L τ) : HodgeMap L (symH τ) :=
  (symH_hodge h.siegel).restrict h.mem

lemma connected_symMT (h : IsSiegel τ) :
    ZConnected (symMT τ : Set (GL (Idx g) ℂ)) :=
  connected_mt (symH_hodge h).regular (symH_hodge h).map_one

open scoped ComplexOrder
open LinearMap.BilinForm

lemma sym_reductive (hc : ZClosed (L : Set (GL (Idx g) ℂ)))
    (hr : DefinedOver ℚ (L : Set (GL (Idx g) ℂ))) (hsim : L ≤ gsp g)
    (h : IsSiegel τ) (hm : symH τ deligneI ∈ L) : Reductive L := by
  apply reductive_of_complement hc hr
  intro W hd hs
  let B := (J (Fin g) ℂ).toBilin'
  have refl : B.IsRefl := by
    intro x y he
    unfold B at *
    rw [toBilin'_apply',dotProduct_mulVec,dotProduct_comm, ← mulVec_transpose,
      J_transpose,neg_mulVec,dotProduct_neg, ← toBilin'_apply',he,neg_zero]
  have hs' : ∀ a ∈ L, ∀ v ∈ B.orthogonal W, a.val *ᵥ v ∈ B.orthogonal W := by
    intro a ha v hv
    obtain ⟨c,hc⟩ := hsim ha
    rw [mem_orthogonal_iff] at hv ⊢
    intro x hx
    let y := (a⁻¹).val *ᵥ x
    rw [show x = a.val *ᵥ y by simp [y]]
    dsimp only [B]
    rw [toBilin'_apply', ← vecMul_transpose, ← dotProduct_mulVec,
      mulVec_mulVec,mulVec_mulVec,hc,smul_mulVec,dotProduct_smul,
      ← toBilin'_apply',hv y (hs _ (L.inv_mem ha) x hx),smul_zero]
  refine ⟨_,(isCompl_orthogonal_iff_disjoint refl).mpr (Submodule.disjoint_def.mpr ?_),hs'⟩
  intro x hx hx'
  have := mem_orthogonal_iff.mp (hs' _ hm _ hx') (star x) (hd cc (.rat _) hx)
  dsimp only [B] at this
  rw [toBilin'_apply',mulVec_mulVec,symH_I h, ← cx_J, ← cx_mul] at this
  by_contra hn
  exact ((Exponential.posDef_map_ofReal_iff _).mpr h.valid.2).dotProduct_mulVec_pos hn |>.ne' this

lemma sym_group (hc : ZClosed (L : Set (GL (Idx g) ℂ)))
    (hr : DefinedOver ℚ (L : Set (GL (Idx g) ℂ)))
    (hn : ZConnected (L : Set (GL (Idx g) ℂ))) (hsim : L ≤ gsp g)
    (h : IsSiegel τ) (hm : ∀ s, symH τ s ∈ L) : SymGroup L τ :=
  ⟨⟨hc,hr,hn,sym_reductive hc hr hsim h (hm _)⟩,fun _ ha => hsim ha,h,hm⟩

lemma symMT_sym (h : IsSiegel τ) : SymGroup (symMT τ) τ :=
  sym_group closed_mt rational_mt (connected_symMT h)
    (mt_le (closed_gsp _) (rational_gsp _) (symH_hodge h).mem) h (mem_mt _)

/-- Restrict a central match to a symplectic similitude group,
provided the derived group and Hodge morphism are already there. -/
lemma Match.restrict (M : Match G L) (hG : QRed G) (hL : QRed L)
    (he : ∀ a ∈ ⁅L,L⁆, IsGSp a) (τ : Mat g) (hs : IsSiegel τ) (hτ : ∀ s, symH τ s ∈ L) :
    ∃ K ≤ L, ⁅L,L⁆ ≤ K ∧ SymGroup K τ ∧
      ∃ M' : Match G K, ∀ a ∈ G, ∀ b ∈ K, M.left.proj a = M.right.proj b →
        M'.left.proj a = M'.right.proj b := by
  let K := zIdentityComponent (L ⊓ gsp g)
  have h : K ≤ L := (zIdentityComponent_le _).trans inf_le_left
  have hd : ⁅L,L⁆ ≤ K := hL.der.connected.le_zIdentityComponent
    (le_inf L.commutator_le_self (fun _ => he _))
  refine ⟨K,h,hd,?_,M.sub_right_der hG hL h hd⟩
  have hm : symMT τ ≤ K := (connected_symMT hs).le_zIdentityComponent
    (le_inf (mt_le hL.closed hL.rational hτ) (symMT_sym hs).le_gsp)
  exact sym_group (hL.closed.inf (closed_gsp _)).zIdentityComponent
    (hL.rational.inf (rational_gsp _)).zIdentityComponent (zConnected_zIdentityComponent _)
    ((zIdentityComponent_le _).trans inf_le_right) hs (fun s => hm (mem_mt _ s))

/-! ## Lie slices -/

section RealSlice
omit [DecidableEq m] [DecidableEq n]

def realSlice (P : Submodule ℂ (Matrix m n ℂ)) : Submodule ℝ (Matrix m n ℝ) where
  carrier := {x | cx x ∈ P}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact show cx (a + b) ∈ P by rw [cx_add]; exact P.add_mem ha hb
  smul_mem' := by
    intro c a ha
    exact show cx (c • a) ∈ P by rw [cx_smul]; exact (P.restrictScalars ℝ).smul_mem _ ha

lemma realSlice_rat {P : Submodule ℂ (Matrix m n ℂ)}
    (h : DefinedOver ℚ (P : Set (Matrix m n ℂ))) :
    Submodule.span ℝ {x | x ∈ realSlice P ∧ ∃ q : Matrix m n ℚ, x = q.map Rat.cast} =
      realSlice P := by
  have hp : Exponential.Siegel.DefinedOver ℚ P := by
    unfold Exponential.Siegel.DefinedOver
    convert h.span_rat_matrix using 1
    congr 1
    ext x
    simp only [mem_ofPred,isRationalPoint_matrix_iff_range]
    simp [eq_comm]
  apply Exponential.Siegel.definedOver
  intro a ha φ
  change cx (coeffMat φ a) ∈ P
  convert hp.coeff (A := cx a) ha (φ.comp (Complex.reLm.restrictScalars ℚ)) using 1
  ext
  simp [cx,coeffMat_apply]

end RealSlice

lemma lieLoc_spec (h : DefinedOver ℚ (L : Set (GL (Idx g) ℂ))) : IsLieLoc L (lieLoc L) := by
  suffices he : ∃ D, IsLieLoc L D by rw [lieLoc,dite_eq_left he]; exact he.choose_spec
  let P := realSlice (lieOf L).toSubmodule
  have hp : Exponential.Siegel.DefinedOver ℚ P := realSlice_rat h.lieOf
  let Q : Submodule ℝ (EndMat g) :=
    { carrier := {x | x ∈ P ∧ InfSp x}
      zero_mem' := ⟨P.zero_mem,InfSp.zero⟩
      add_mem' := fun ha hb => ⟨P.add_mem ha.1 hb.1,ha.2.add hb.2⟩
      smul_mem' := fun _ _ ha => ⟨P.smul_mem _ ha.1,ha.2.smul _⟩ }
  refine ⟨⟨Q,?_,fun _ ha => ha.2,?_⟩,fun _ => Iff.rfl⟩
  · intro a b ha hb
    refine ⟨?_,ha.2.bracket hb.2⟩
    change cx _ ∈ lieOf L
    rw [cx_sub,cx_mul,cx_mul]
    exact (lieOf L).lie_mem ha.1 hb.1
  · apply Exponential.Siegel.definedOver
    exact fun _ ha φ => ⟨hp.coeff ha.1 φ,ha.2.coeffMat φ⟩

lemma affine_curve_iff (hc : ZClosed (G : Set (GL n ℂ))) (f : ℂˣ →* GL n ℂ)
    (hf : Regular f) (A B : Matrix n n ℂ) (h : ∀ z, (f z).val = (z : ℂ) • A + B) :
    (∀ z, f z ∈ G) ↔ A ∈ lieOf G := by
  have := TangentTheory.assemblyStep
  have hd : cocharDeriv f = A := by
    unfold cocharDeriv
    simp_rw [h]
    rw [ZTangent.deriv_add _ (vRegular_matrix.mpr (regular_units_val.smul regular_const))
      vRegular_const, ZTangent.deriv_smul _ regular_units_val vRegular_const,
      ZTangent.unitsDir_eval, ZTangent.deriv_const, ZTangent.deriv_const]
    simp
  rw [← hd]
  exact ⟨cocharDeriv_mem f hf,LieTheory.cochar_mem hc f hf⟩

lemma hMatrix_lie_iff (hc : ZClosed (G : Set (GL n ℂ)))
    (f : Deligne →* GL n ℂ) (hf : Regular f)
    (he : ∀ s, (f s).val = hMatrix T s) :
    (∀ s, f s ∈ G) ↔ 1 ∈ lieOf G ∧ T ∈ lieOf G := by
  let P := (2 : ℂ)⁻¹ • (1 : Matrix n n ℂ) + (2 * I)⁻¹ • T
  have hd : (∀ z, f (z,z) ∈ G) ↔ (1 : Matrix n n ℂ) ∈ lieOf G :=
    affine_curve_iff hc (f.comp ((MonoidHom.id _).prod (MonoidHom.id _)))
      (hf.comp (regular_id.prodMk regular_id)) 1 0
      (fun z => show (f (z,z)).val = _ by rw [he,HMatrix.diag,add_zero])
  have hl : (∀ z, f (z,1) ∈ G) ↔ P ∈ lieOf G :=
    affine_curve_iff hc (f.comp ((MonoidHom.id _).prod 1))
      (hf.comp (regular_id.prodMk regular_const)) P (1-P)
      (fun z => show (f (z,1)).val = _ by rw [he]; simp only [hMatrix,P,Units.val_one]; module)
  constructor
  · intro h
    have h1 := hd.mp fun _ => h _
    refine ⟨h1,?_⟩
    have hT := (lieOf G).sub_mem (hl.mp fun _ => h _) ((lieOf G).smul_mem (2 : ℂ)⁻¹ h1)
    dsimp [P] at hT
    rw [add_sub_cancel_left] at hT
    simpa only [smul_smul, mul_inv_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
      Complex.I_ne_zero), one_smul] using (lieOf G).smul_mem (2 * I) hT
  · rintro ⟨h1,hT⟩ ⟨z,w⟩
    rw [show (z,w) = (z * w⁻¹,1) * (w,w) by simp, map_mul]
    exact G.mul_mem (hl.mpr ((lieOf G).add_mem ((lieOf G).smul_mem _ h1)
      ((lieOf G).smul_mem _ hT)) _) (hd.mpr h1 _)

lemma symH_mem_iff (hc : ZClosed (L : Set (GL (Idx g) ℂ))) (h : IsSiegel τ) :
    (∀ s, symH τ s ∈ L) ↔ 1 ∈ lieOf L ∧ cx (C τ) ∈ lieOf L :=
  hMatrix_lie_iff hc ⟨⟨symH τ,(symH_hodge h).map_one⟩,(symH_hodge h).map_mul⟩
    (symH_hodge h).regular (symH_val h)

lemma SymGroup.loc_mem (h : SymGroup L τ) : τ ∈ loc (lieLoc L) :=
  ⟨h.siegel,(lieLoc_spec h.qred.rational _).mpr
    ⟨((symH_mem_iff h.qred.closed h.siegel).mp h.mem).2,h.siegel.infSp⟩⟩

lemma SymGroup.of_loc (h : SymGroup L τ) {z} (hz : z ∈ loc (lieLoc L)) : SymGroup L z :=
  ⟨h.qred,h.sim,hz.1,(symH_mem_iff h.qred.closed hz.1).mpr
    ⟨((symH_mem_iff h.qred.closed h.siegel).mp h.mem).1,
      ((lieLoc_spec h.qred.rational _).mp hz.2).1⟩⟩

/-! ## From simultaneous CM eigenspaces to toric MT -/

lemma mt_center_of_comm (h : ∀ (σ : GalC) s t, Commute (twist σ (x s)) (x t)) :
    mt x ≤ subgroupCenter (mt x) := by
  let S := {a | ∃ (σ : GalC) (s : Deligne), twist σ (x s) = a}
  have hd : DefinedOver ℚ S := by
    rintro σ _ _ ⟨w,s,rfl⟩; exact ⟨_,_,twist_trans _ _ _⟩
  have hm : mt x ≤ Subgroup.centralizer S := by
    apply mt_le (zClosed_centralizer _) hd.centralizer
    rintro t _ ⟨σ,s,rfl⟩
    exact h σ s t
  exact mt_le closed_mt.subgroupCenter rational_mt.subgroupCenter
    (fun s => mem_subgroupCenter.mpr ⟨mem_mt x s, fun _ hb =>
      (hm hb _ ⟨RingEquiv.refl _,s,twist_refl _⟩).symm⟩)

lemma isTorus_symMT_of_isCM (h : IsSiegel τ) {E : Type} [Field E]
    (hc : IsCM τ E) : IsTorus (symMT τ) := by
  rw [(symMT_sym h).qred.torus_iff]
  apply mt_center_of_comm
  intro σ s t
  rw [Commute,SemiconjBy]
  apply Units.ext
  rw [Units.val_mul,Units.val_mul]
  apply toLin'.injective
  apply LinearMap.ext_on hc
  rintro _ ⟨p,v,i,hv,rfl⟩
  have eig (z) (j : E →+* ℂ) : ∃ c : ℂ, (symH τ z).val *ᵥ (j ∘ v) = c • (j ∘ v) := by
    rw [symH_val h,hMatrix,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec]
    rw [show cx (C τ) *ᵥ _ = _ from hv j,smul_smul, ← add_smul]
    exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := eig t i
  obtain ⟨b,hb⟩ := eig s (σ.symm.toRingHom.comp i)
  have h' := congrArg (twist σ) hb
  rw [twist_matrix_mulVec,twist_smul] at h'
  change (twist σ (symH τ s)).val *ᵥ twist σ (twist σ.symm (i ∘ v)) =
    twist σ b • twist σ (twist σ.symm (i ∘ v)) at h'
  rw [twist_twist_symm] at h'
  rw [toLin'_apply,toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec,ha,h',
    mulVec_smul,mulVec_smul,h',ha,smul_comm]

/-! ## Positivity and topology -/

omit [Fintype n] [Fintype m] [DecidableEq m] [DecidableEq n] in
lemma re_cx (A : Matrix m n ℝ) : (cx A).map Complex.re = A := by
  ext; rfl

omit [Fintype n] [Fintype m] [DecidableEq m] [DecidableEq n] in
lemma cx_inj : Function.Injective (cx (m := m) (n := n)) :=
  Function.LeftInverse.injective (show Function.LeftInverse (·.map Complex.re) cx from re_cx)

omit [Fintype n] [Fintype m] [DecidableEq m] [DecidableEq n] in
lemma cx_re {A : Matrix m n ℂ} (h : twist cc A = A) : cx (A.map Complex.re) = A := by
  ext i j
  exact Complex.conj_eq_iff_re.mp (congrArg (fun B => B i j) h)

def structureMat (y : HMap (Idx g)) : EndMat g :=
  (y deligneI).val.map Complex.re

def polarized (y : HMap (Idx g)) : Prop :=
  (J (Fin g) ℝ * structureMat y).PosDef

lemma structure_symH (h : IsSiegel τ) : structureMat (symH τ) = C τ := by
  rw [structureMat,symH_I h,re_cx]

lemma polarized_symH (h : IsSiegel τ) : polarized (symH τ) := by
  rw [polarized,structure_symH h]; exact h.valid.2

lemma continuous_structure : Continuous (structureMat (g := g)) := by
  unfold structureMat
  fun_prop

lemma continuous_symH {X : Type*} [TopologicalSpace X] {z : X → Mat g}
    (hz : Continuous z) (h : ∀ x, IsSiegel (z x)) : Continuous (fun x => symH (z x)) := by
  have hc : Continuous (fun x => C (z x)) :=
    continuous_iff_continuousAt.mpr (fun x => (h x).analyticAt_C.continuousAt.comp hz.continuousAt)
  have hv s : Continuous (fun x => (symH (z x) s).val) := by
    simp_rw [fun x => symH_val (h x) s]
    unfold hMatrix cx
    fun_prop
  apply continuous_pi
  intro s
  refine Units.continuous_iff.mpr ⟨hv s,?_⟩
  have hi (x) : (symH (z x) s)⁻¹ = symH (z x) s⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [← (symH_hodge (h x)).map_mul,mul_inv_cancel,
      (symH_hodge (h x)).map_one])
  simp_rw [hi]
  exact hv _

lemma symH_inv (h : IsSiegel τ) : ofC (structureMat (symH τ)) = τ := by
  rw [structure_symH h,h.ofC_C]

lemma continuous_unsymH {X : Type*} [TopologicalSpace X] {z : X → Mat g}
    (h : ∀ x, IsSiegel (z x)) (hc : Continuous (fun x => symH (z x))) :
    Continuous z := by
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  have hf : ContinuousAt (fun y => ofC (structureMat (symH (z y)))) x :=
    ContinuousAt.comp (f := fun y => structureMat (symH (z y))) (g := ofC)
      (by rw [structure_symH (h _)]; exact (h x).valid.analyticAt_ofC.continuousAt)
      (continuous_structure.comp hc).continuousAt
  simpa only [fun y => symH_inv (h y)] using hf

structure CompatibleH (L : Subgroup (GL (Idx g) ℂ)) (y : HMap (Idx g)) : Prop where
  sq : structureMat y * structureMat y = -1
  infSp : InfSp (structureMat y)
  mem (s) : y s ∈ L
  matrix (s) : (y s).val = hMatrix (cx (structureMat y)) s

lemma CompatibleH.of_polarized {y} (hy : CompatibleH L y) (hp : polarized y)
    (h : SymGroup L τ) : y ∈ symH '' loc (lieLoc L) := by
  have hv : Valid (structureMat y) := ⟨hy.sq,hp⟩
  have he : symH (ofC (structureMat y)) = y :=
    funext fun s => Units.ext (by rw [symH_val hv.ofC_siegel,hv.C_ofC,hy.matrix])
  exact ⟨_,SymGroup.loc_mem ⟨h.qred,h.sim,hv.ofC_siegel,he.symm ▸ hy.mem⟩,he⟩

lemma clopen_polarized {X : Type*} [TopologicalSpace X] {y : X → HMap (Idx g)}
    (hc : Continuous y) (hy : ∀ x, CompatibleH L (y x)) :
    IsClopen {x | polarized (y x)} := by
  let f (x) := J (Fin g) ℝ * structureMat (y x)
  have hf : Continuous f := continuous_const.mul (continuous_structure.comp hc)
  have hs (x) : (f x).IsSymm := (hy x).infSp
  have hu (x) : IsUnit (f x) := by
    have aux (a : EndMat g) (ha : a * a = -1) : IsUnit a :=
      ⟨⟨a,-a,by rw [mul_neg,ha,neg_neg],by rw [neg_mul,ha,neg_neg]⟩,rfl⟩
    exact (aux _ (J_squared _ _)).mul (aux _ (hy x).sq)
  change IsClopen {x | (f x).PosDef}
  refine ⟨?_, isOpen_iff_mem_nhds.mpr (fun x h =>
    (hf.continuousAt.eventually (MatrixAnalytic.eventually_posDef h)).mono
      (fun u e => e (hs u)))⟩
  have e x : (f x).PosDef ↔ ∀ v, 0 ≤ star v ⬝ᵥ f x *ᵥ v := by
    refine (show (f x).PosDef ↔ (f x).PosSemidef from
      ⟨PosDef.posSemidef,fun h => (PosSemidef.posDef_iff_isUnit h).mpr (hu x)⟩).trans ?_
    rw [posSemidef_iff_dotProduct_mulVec,isHermitian_iff_isSymm,and_iff_right (hs x)]
  simp_rw [e, ofPred_forall]
  exact isClosed_iInter (fun v => isClosed_le continuous_const (by fun_prop))

lemma deligneI_twist : twist cc deligneI.swap = deligneI := by
  apply Prod.ext <;> apply Units.ext
  · change cc (-I) = I; rw [map_neg,show cc I = -I from Complex.conj_I,neg_neg]
  · exact Complex.conj_I

lemma HodgeMap.real_I (hx : HodgeMap G x) : twist cc (x deligneI) = x deligneI := by
  rw [← hx.real,deligneI_twist]

lemma structure_cx {y} (hy : HodgeMap L y) :
    cx (structureMat y) = (y deligneI).val := cx_re (congrArg Units.val hy.real_I)

lemma SymGroup.der_shape (h : SymGroup L τ) {a} (ha : a ∈ ⁅L,L⁆) {y}
    (hy : HodgeMap L y) (he : conjH a (symH τ) = y) :
    cx (structureMat y) = a.val * cx (C τ) * (a⁻¹).val ∧
    cx (J (Fin g) ℝ * structureMat y) =
      (a⁻¹).valᵀ * cx (J (Fin g) ℝ * C τ) * (a⁻¹).val := by
  have h' : cx (structureMat y) = a.val * cx (C τ) * (a⁻¹).val := by
    rw [structure_cx hy, ← he,conjH,Units.val_mul,Units.val_mul,symH_I h.siegel]
  refine ⟨h',?_⟩
  rw [cx_mul,h',cx_mul,cx_J]
  nth_rw 1 [← gsp_der h.le_gsp ((⁅L,L⁆).inv_mem ha)]
  simp [mul_assoc]

lemma SymGroup.der_compatible (h : SymGroup L τ) {a} (ha : a ∈ ⁅L,L⁆) {y}
    (hy : HodgeMap L y) (he : conjH a (symH τ) = y) : CompatibleH L y := by
  obtain ⟨hT,hJ⟩ := h.der_shape ha hy he
  refine ⟨?_,?_,hy.mem,?_⟩
  · apply cx_inj
    rw [cx_mul,hT,cx_neg,cx_one]
    simp only [mul_assoc,Units.inv_mul_cancel_left]
    rw [← mul_assoc (cx _),cx_sq h.siegel.valid.1,neg_mul,one_mul,mul_neg,Units.mul_inv]
  · have hs : (J (Fin g) ℝ * C τ).IsSymm := h.siegel.infSp
    apply cx_inj
    rw [cx_transpose,hJ,transpose_mul,transpose_mul,transpose_transpose,
      ← cx_transpose,hs.eq,mul_assoc]
  · intro s
    rw [hT, ← HMatrix.conj, ← symH_val h.siegel, ← he]; rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma conjTranspose_cc (A : Matrix m n ℂ) : Aᴴ = (twist cc A)ᵀ := rfl

lemma SymGroup.transport (h : SymGroup L τ) {a} (ha : a ∈ ⁅L,L⁆) (hr : IsRationalPoint ℝ a) :
    conjH a (symH τ) ∈ symH '' loc (lieLoc L) := by
  have hy : HodgeMap L (conjH a (symH τ)) := by
    simpa only [conj_self (L.commutator_le_self ha)] using h.hodge.conj hr
  refine (h.der_compatible ha hy rfl).of_polarized ?_ h
  apply (Exponential.posDef_map_ofReal_iff _).mp
  change (cx _).PosDef
  have had : (a⁻¹).valᴴ = (a⁻¹).valᵀ :=
    congrArg (fun b : GL (Idx g) ℂ => b.valᵀ) (real_point.mp hr.inv)
  rw [(h.der_shape ha hy rfl).2, ← had]
  exact ((Exponential.posDef_map_ofReal_iff _).mpr h.siegel.valid.2).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit (a⁻¹).isUnit)

end OAI.NumberTheory.Transcendence.MixedTate.Jets
