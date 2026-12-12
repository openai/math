module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Access
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Period
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NCriterion

/-!
# Motivated operations and the correspondence theorem

We verify a number of maps are morphisms of systems. The decoders
let us reason about matrices via their action on classes. Period
jumps are included automatically by Access.

Using the characterization of motivated classes via operations, we
identify categorical invariants on the pieces. Combined with PD and
Künneth this identifies the morphism spaces in terms of kernels.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function Matrix Module

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti Groups

variable {X Y : SP} {i j k : ℤ} {n m p : Type}

namespace Frame

lemma extend_basis (r : Frame X i n) (a : n) :
    extendH ℚ ℂ _ i (r.basis a) = r.c a :=
  (r.bc a).symm

lemma coord_rat (r : Frame X i n) (x) : IsRationalPoint ℚ (r.coord x) :=
  isRationalPoint_pi_iff.mpr fun _ => isRationalPoint_iff.mpr ⟨_, rfl⟩

lemma columns_rat (r : Frame X i n) (x : m → _) : IsRationalPoint ℚ (r.columns x) :=
  isRationalPoint_matrix_iff.mpr fun _ _ => isRationalPoint_iff.mpr ⟨_, rfl⟩

variable [Fintype n] [Fintype m] [Fintype p]

def decode (r : Frame X i n) : (n → ℂ) ≃ₗ[ℂ] X.H ℂ i :=
  r.c.equivFun.symm

lemma decode_apply (r : Frame X i n) (v) :
    r.decode v = ∑ a, v a • r.c a :=
  Basis.equivFun_symm_apply ..

lemma decode_coord (r : Frame X i n) (x) :
    r.decode (r.coord x) = extendH ℚ ℂ _ _ x := by
  conv_rhs => rw [← r.basis.sum_repr x]
  simp only [map_sum, map_smul, extend_basis, decode_apply, coord, Rat.cast_smul_eq_qsmul]

lemma decode_columns (r : Frame X i n) (x : m → _) (v) :
    r.decode (r.columns x *ᵥ v) = ∑ a, v a • extendH ℚ ℂ _ _ (x a) := by
  have : r.columns x *ᵥ v = ∑ a, v a • r.coord (x a) := by
    ext b
    simp [mulVec, dotProduct, columns, Finset.sum_apply, mul_comm]
  rw [this, map_sum]
  simp_rw [map_smul, decode_coord]

lemma decode_pull (r : Frame X i n) (s : Frame Y i m) (f : X.alg ⟶ Y.alg) (v) :
    r.decode (r.pullMap s f *ᵥ v) = pullH ℂ (f.an SP.qc) i (s.decode v) := by
  rw [pullMap, decode_columns]
  simp only [extendH_pullH, extend_basis,
    decode_apply, map_sum, map_smul]

lemma decode_one (r : Frame X 0 n) (v) :
    r.decode (r.oneMap *ᵥ v) = constClass X.pt (v ()) := by
  rw [oneMap, decode_columns, Fintype.sum_unique, extendH_constClass]
  rw [map_one, ← constClass_smul, smul_eq_mul, mul_one]

lemma decode_cup (r : Frame X i n) (s : Frame X j m) (b : Frame X k p)
    (h : i + j = k) (v w) :
    b.decode (r.cupMap s b h *ᵥ vecTensor v w) = cupH h (r.decode v) (s.decode w) := by
  rw [cupMap, decode_columns, decode_apply, map_sum, LinearMap.sum_apply]
  simp only [extendH_cupH, extend_basis, Fintype.sum_prod_type, vecTensor_apply, map_smul]
  simp_rw [LinearMap.smul_apply, decode_apply, map_sum, map_smul, Finset.smul_sum, mul_smul]

lemma decode_cross (r : Frame X i n) (s : Frame Y j m) (b : Frame (X.prod Y) k p)
    (h : i + j = k) (v w) :
    b.decode (r.crossMap s b h *ᵥ vecTensor v w) =
      external X Y h (r.decode v) (s.decode w) := by
  rw [crossMap, decode_columns, external, decode_apply, map_sum, map_sum, LinearMap.sum_apply]
  simp only [external, extendH_cupH, extendH_pullH, extend_basis,
    Fintype.sum_prod_type, vecTensor_apply, map_smul]
  simp_rw [LinearMap.smul_apply, decode_apply, map_sum, map_smul, Finset.smul_sum, mul_smul]

variable [DecidableEq n] [DecidableEq m] [DecidableEq p]

lemma piece_zero (r : Frame X i n) : r.piece 0 = r.plain :=
  RSys.tateTwist_zero ..

lemma piece_T (r : Frame X i n) (t) (g : Op) :
    ((r.piece t).T g).val = (g.chi : ℂ)^t • (g.gl X r.c).val := by
  rw [piece, RSys.tateTwist_T, gl_smul_val]
  change (gl1 (gl1.symm _) ^ t : ℂˣ).val • (g.gl X r.c).val = _
  rw [gl1.apply_symm_apply, Units.val_zpow_eq_zpow_val]

lemma decode_T (r : Frame X i n) (t) (g : Op) (v) :
    r.decode (((r.piece t).T g).val *ᵥ v) =
      (g.chi : ℂ)^t • g.act X i (r.decode v) := by
  rw [piece_T, Matrix.smul_mulVec, map_smul, g.gl_val]
  congr 1
  obtain ⟨x,rfl⟩ := r.c.equivFun.surjective v
  rw [decode, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  exact LinearMap.toMatrix_mulVec_repr ..

variable [Access]

lemma pull_hom (r : Frame X i n) (s : Frame Y i m)
    (f : X.alg ⟶ Y.alg) (t : ℤ) :
    (s.piece t).IsHom (r.piece t) (r.pullMap s f) := by
  apply hom_of_read (s.read_piece _) (r.read_piece _)
  · exact r.columns_rat _
  intro g
  refine Matrix.mulVec_injective (funext fun v => r.decode.injective ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, decode_pull, decode_T, decode_T,
    decode_pull, map_smul, g.pull]

lemma one_hom (r : Frame X 0 n) :
    (RSys.unit qbar Op).IsHom (r.piece 0) r.oneMap := by
  apply hom_of_read .unit (r.read_piece _)
  · exact r.columns_rat _
  intro g
  refine Matrix.mulVec_injective (funext fun v => r.decode.injective ?_)
  rw [RSys.unit_T, Units.val_one, Matrix.mul_one, ← mulVec_mulVec,
    decode_one, decode_T, decode_one, zpow_zero, one_smul,
    ← mul_one (v ()), ← smul_eq_mul, constClass_smul, map_smul, g.unit]

private lemma bilinear_hom {Z : SP}
    {r : Frame X i n} {s : Frame Y j m} {b : Frame Z k p} {t u : ℤ}
    {f : Matrix p (n × m) ℂ} (rat : IsRationalPoint ℚ f)
    (h : ∀ (g : Op) x y,
      b.decode (f *ᵥ vecTensor (((r.piece t).T g).val *ᵥ x) (((s.piece u).T g).val *ᵥ y)) =
      b.decode ((((b.piece (t+u)).T g).val *ᵥ (f *ᵥ vecTensor x y)))) :
    ((r.piece t).tens (s.piece u)).IsHom (b.piece (t+u)) f := by
  apply hom_of_read ((r.read_piece _).tens (s.read_piece _)) (b.read_piece _) rat
  intro g
  refine Matrix.mulVec_injective (funext fun v => ?_)
  induction v using vecTensor_induction with
  | add _ _ h₁ h₂ => rw [mulVec_add, mulVec_add, h₁, h₂]
  | tmul =>
    rw [← mulVec_mulVec, ← mulVec_mulVec, RSys.tens_T, glTens_val, kronecker_mulVec_vecTensor]
    exact b.decode.injective (h ..)
lemma cup_hom (r : Frame X i n) (s : Frame X j m) (b : Frame X k p)
    (h : i + j = k) (t u : ℤ) :
    ((r.piece t).tens (s.piece u)).IsHom (b.piece (t+u)) (r.cupMap s b h) := by
  apply bilinear_hom
  · exact b.columns_rat _
  intro g x y
  rw [decode_cup, decode_T, decode_T, decode_T, decode_cup, g.cup,
    zpow_add₀ g.chi.ne_zero, map_smul (cupH h), LinearMap.smul_apply, map_smul, mul_smul]

lemma cross_hom (r : Frame X i n) (s : Frame Y j m) (b : Frame (X.prod Y) k p)
    (h : i + j = k) (t u : ℤ) :
    ((r.piece t).tens (s.piece u)).IsHom (b.piece (t+u)) (r.crossMap s b h) := by
  apply bilinear_hom
  · exact b.columns_rat _
  intro g x y
  rw [decode_cross, decode_T, decode_T, decode_T, decode_cross]
  simp only [external, map_smul, LinearMap.smul_apply, g.cup, g.pull _ X, g.pull _ Y,
    zpow_add₀ g.chi.ne_zero, mul_smul]
  exact smul_comm ..

end Frame

namespace Op

/-- Homogeneous rescaling. -/
def rescale (g : Op) (a : ℂˣ) : Op where
  act X i := (g.act X i).trans (LinearEquiv.smulOfNeZero ℂ _ _
    (zpow_ne_zero i (Units.ne_zero a)))
  chi := g.chi / a^2
  pull X Y f _ y := by
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, map_smul, g.pull]
  cup X i j k h x y := by
    subst k
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply,
      zpow_add₀ a.ne_zero, g.cup]
    rw [map_smul (cupH _), LinearMap.smul_apply, map_smul, mul_smul]
  hyperplane ι _ _ x := by
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply,
      g.hyperplane]
    simp [div_eq_mul_inv, mul_smul]

lemma rescale_act (g : Op) (a : ℂˣ) (x : X.H ℂ i) :
    (g.rescale a).act X i x = (a : ℂ)^i • g.act X i x := rfl

lemma from_unscaled {t : ℤ} (e : i = 2 * t) {x : X.H ℂ i}
    (h : ∀ g : Op, g.chi = 1 → g.act X i x = x) (g : Op) :
    (g.chi : ℂ)^t • g.act X i x = x := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (g.chi : ℂ) (n := 2) (by decide)
  let b : ℂˣ := Units.mk0 a fun hz => g.chi.ne_zero (ha.symm.trans (by rw [hz]; norm_num))
  have sq : b^2 = g.chi := Units.ext ha
  have := h (g.rescale b) (show g.chi / b^2 = 1 by rw [sq, div_self'])
  subst i
  rw [rescale_act, zpow_mul] at this
  rw [← ha]
  exact this

def neutral : Op where
  act _ _ := LinearEquiv.refl _ _
  chi := 1
  pull _ _ _ _ := by intros; rfl
  cup _ _ _ _ _ _ _ := rfl
  hyperplane := by simp

/-- Weight cocharacter operations. -/
def grading (a : ℂˣ) : Op := neutral.rescale a

lemma grading_chi (a : ℂˣ) : (grading a).chi = (a^2)⁻¹ := one_div _

lemma grading_act (a : ℂˣ) (x : X.H ℂ i) :
    (grading a).act X i x = (a : ℂ)^i • x := rfl

end Op

lemma FixedCriterion.odd (fc : FixedCriterion) (X : SP) (i : ℤ) (hi : Odd i) :
    X.motivated i = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have := (fc X i x).mp hx (Op.grading (-1)) (by simp [Op.grading_chi])
  rw [Op.grading_act, Units.val_neg, Units.val_one, hi.neg_one_zpow] at this
  rw [Submodule.mem_bot]
  apply (map_eq_zero_iff _ (extendH_injective ℚ ℂ X.pt i)).mp
  exact (smul_eq_zero.mp (show ((-1:ℂ)-1) • extendH ℚ ℂ X.pt i x = 0 by
    rw [sub_smul, one_smul, this, sub_self])).resolve_left (by norm_num)

namespace Frame

variable [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

lemma grading (r : Frame X i n) (t : ℤ) (a : ℂˣ) :
    ((r.piece t).T (Op.grading a)).val = (a : ℂ)^(i - 2*t) • 1 := by
  refine Matrix.mulVec_injective (funext fun v => r.decode.injective ?_)
  rw [decode_T, Op.grading_chi, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Op.grading_act, Matrix.smul_mulVec, one_mulVec, map_smul,
    sub_eq_add_neg, add_comm, zpow_add₀ a.ne_zero, zpow_neg, zpow_mul, inv_zpow, mul_smul]
  rfl

lemma weight {r : Frame X i n} {s : Frame Y j m} {t u} {f}
    (h : (r.piece t).IsHom (s.piece u) f) (hf : f ≠ 0) :
    i - 2*t = j - 2*u := by
  have e := h.comm (Op.grading (Units.mk0 2 (by norm_num)))
  rw [grading, grading, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one] at e
  apply (zpow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_zpow, Complex.ofReal_ofNat]
  exact smul_left_injective ℂ hf e

lemma cycles [Access] (fc : FixedCriterion) (r : Frame X i n) {t}
    (e : i = 2 * t) (x : X.H ℚ i) :
    x ∈ X.motivated i ↔ (r.piece t).IsInvariant (r.coord x) := by
  rw [fc]
  constructor
  · intro h
    refine RSys.isInvariant_iff_gen.mpr ⟨r.coord_rat _, fun a => r.decode.injective ?_⟩
    rw [← (r.read_piece t).read, decode_T, decode_coord]
    exact Op.from_unscaled e h _
  · intro h g hg
    have := congrArg r.decode (h.fixed g)
    rwa [decode_T, hg, Units.val_one, one_zpow, one_smul, decode_coord] at this

lemma kernel [Access] (fc : FixedCriterion) (B : Blocks)
    (r : Frame X i n) (s : Frame Y j m) {b : Frame X k n}
    {h : i + k = 2 * X.dim} {ω} (pd : r.DualTo b h ω)
    {t u} (wt : i - 2 * t = j - 2 * u) (f : Matrix m n ℚ) :
    (r.piece t).IsHom (s.piece u) (f.map (algebraMap ℚ ℂ)) ↔
      b.kernelClass s f ∈ (X.prod Y).motivated (k+j) := by
  let := B.toFrameFacts
  obtain ⟨l,⟨c⟩⟩ := FrameFacts.exists_frame (X.prod Y) (k+j)
  have eq : c.coord (b.kernelClass s f) =
      b.crossMap s c rfl *ᵥ (f.map (algebraMap ℚ ℂ)).vec := by
    apply c.decode.injective
    rw [decode_coord, kernelClass, map_sum, crossMap, decode_columns]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = (f.vec a : ℂ) • _
    rw [map_smul, Rat.cast_smul_eq_qsmul]
  obtain ⟨hc,hi⟩ := B.cross b s c rfl (X.dim - t) u
  have mono := hc.comp ((B.dual pd t).tens (RSys.isHom_id _))
  rw [one_kronecker_one, Matrix.mul_one] at mono
  have hw : k + j = 2 * (X.dim - t + u) := by omega
  rw [cycles fc c hw, eq, ← RSys.isInvariant_vec_iff]
  refine ⟨fun hf => hf.map mono, fun hf => RSys.isInvariant_iff_gen.mpr ⟨?_, fun a => hi ?_⟩⟩
  · exact isRationalPoint_pi_iff.mpr fun _ => isRationalPoint_iff.mpr ⟨_, rfl⟩
  · rw [mulVec_mulVec, mono.gen_comm, ← mulVec_mulVec]
    exact hf.fixed_gen a

end Frame

theorem Correspondences.assemblyStep [Access] (fc : FixedCriterion) (B : Blocks)
    (C : PreservesComponents) : Correspondences where
  odd := fc.odd
  cycles r e := Frame.cycles fc r e
  weight := Frame.weight
  kernel r s _ _ _ pd wt := Frame.kernel fc B r s pd wt
  components := C

end OAI.NumberTheory.Transcendence.MixedTate.Andre
