module

public import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
public import OAI.NumberTheory.Transcendence.MixedTate.Joint.KummerBasic
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard
public import OAI.NumberTheory.Transcendence.MixedTate.AV.RDR

/-!
# Kummer extensions as 1-motives

Explicit frame yielding the exact system `kummer z` for any logarithm
of an algebraic number. Works even for z = 0.

We mark the multiplicative group by the point exp(z). Betti coordinates
correspond to a positive loop, and a path with logarithmic integral z.
For the lifted motive use the product with an additive group, marking
the point (exp(z),1). Its lifted periods are immediately computable
in the standard Lie coordinates and form a nonsingular matrix, which
by the universal-vector-extension theorem confirms it is universal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KummerMotive

open AGp AlgebraicGeometry Groups Matrix
open scoped TensorProduct

variable (z : logSpace)

@[implicit_reducible] def motive : OneMotive qbar where
  G := GmGroup qbar
  semi := (isTorus_gm qbar).semiData
  r := 1
  u := AddMonoidHom.mk'
    (fun y : Fin 1 → ℤ => y 0 • (gmPt _).symm (.ofMul (logExp z)))
    (by simp [add_smul])

@[implicit_reducible] def ext : (motive z).VecExt :=
  (motive z).splitExt (isVector_ga qbar) <|
    AddMonoidHom.mk' (fun y : Fin 1 → ℤ => (gaPt _).symm (y 0 : qbar)) (by simp)

lemma rank : (motive z).rank = 2 := by
  change (GmGroup _).dim + (trivialGp _).dim + 1 = 2
  simp

def coord {R : Type} [CommRing R] [IsLocalRing R] (s : (Sp qbar).pt R) :
    ((GmGroup qbar).prod (GaGroup qbar)).Lie s ≃ₗ[R] (Fin 2 → R) :=
  (prodLieEquiv _ _ _).trans (((gmLie s).prodCongr (gaLie s)).trans
    (LinearEquiv.finTwoArrow R R).symm)

section

variable {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp qbar).pt R}
variable (v : ((GmGroup qbar).prod (GaGroup qbar)).Lie s)

lemma coord_zero : coord s v 0 = gmLie s ((fst _ _).d s v) := rfl

lemma coord_one : coord s v 1 = gaLie s ((snd _ _).d s v) := rfl

lemma coord_extend (w : ((GmGroup qbar).prod (GaGroup qbar)).ratLie) (i : Fin 2) :
    coord s (AGp.extend _ _ w) i = s.toRingHom (coord _ w i) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [coord_zero, d_extend, gmLie_extend, coord_zero]
  · rw [coord_one, d_extend, gaLie_extend, coord_one]

end

def dBasis : Module.Basis (Fin 2) qbar ((GmGroup qbar).prod (GaGroup qbar)).ratLie :=
  Module.Basis.ofEquivFun (coord _)

lemma coord_eq :
    coord qbarPt = (extendBasis qbarPt dBasis).equivFun := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on_range (span_extend _ _)
  intro w
  ext i
  rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, coord_extend, equivFun_extend]
  simp only [dBasis, Module.Basis.equivFun_ofEquivFun]

private abbrev s₀ := Sp.pt (.id qbar)

lemma gm_u (y : (motive z).Y) :
    gmPt _ ((motive z).u y) = Additive.ofMul ((logExp z) ^ y (0 : Fin 1)) := by
  change gmPt s₀ (y (0 : Fin 1) • (gmPt s₀).symm (.ofMul (logExp z))) = _
  rw [map_zsmul, AddEquiv.apply_symm_apply]
  rfl

lemma val_u (y : (motive z).Y) :
    ((gmPt qbarPt ((GmGroup qbar).ratMap _ ((motive z).u y))).toMul.val : ℂ)
      = Complex.exp ((y (0 : Fin 1) : ℂ) * z) := by
  rw [gmPt_ratMap, gm_u, Complex.exp_int_mul]
  change qbarPt.toRingHom (logExp z ^ y (0 : Fin 1)).val = _
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
  simp [qbarPt, logExp]

lemma val_snd (y : (motive z).Y) :
    gaPt _ ((snd (GmGroup qbar) _).pt _ ((ext z).u y)) = (y (0 : Fin 1) : qbar) := by
  change gaPt s₀ ((snd (GmGroup qbar) _).pt s₀
    (pairPt ((motive z).u y) ((gaPt s₀).symm (y (0 : Fin 1) : qbar)))) = _
  rw [snd_pairPt, AddEquiv.apply_symm_apply]

variable [ExpTheory]

lemma gm_exp (v : (GmGroup qbar).Lie qbarPt) :
    (gmPt qbarPt ((GmGroup qbar).exp qbarPt v)).toMul.val = Complex.exp (gmLie qbarPt v) :=
  (gmCoords qbar).val_exp v ()

lemma exp_iff (u : (motive z).Y) (w : (GmGroup qbar).Lie qbarPt) :
    (GmGroup qbar).exp qbarPt w = (GmGroup qbar).ratMap qbarPt ((motive z).u u) ↔
    Complex.exp (gmLie qbarPt w) = Complex.exp ((u (0 : Fin 1) : ℂ) * z) := by
  rw [← gm_exp, ← val_u]
  exact ((Units.val_injective.comp Additive.toMul.injective).comp
    (gmPt qbarPt).injective).eq_iff.symm

/-- Element of Betti lattice with the given coordinates. -/
def element (v : Fin 2 → ℤ) : (motive z).Lattice where
  u := fun _ => v 1
  log := (gmLie qbarPt).symm ((v 0 : ℂ) * tatePeriod + (v 1 : ℂ) * z)
  exp_log := by
    apply (exp_iff z (fun _ => v 1) _).mpr
    rw [LinearEquiv.apply_symm_apply, Complex.exp_add, Complex.exp_int_mul,
      tatePeriod, Complex.exp_two_pi_mul_I, _root_.one_zpow, one_mul]

lemma element_u (v : Fin 2 → ℤ) (i) : (element z v).u i = v 1 := rfl

lemma element_log (v : Fin 2 → ℤ) :
    gmLie qbarPt (element z v).log = (v 0 : ℂ) * tatePeriod + (v 1 : ℂ) * z :=
  (gmLie qbarPt).apply_symm_apply _

lemma element_add (v w : Fin 2 → ℤ) :
    element z (v+w) = element z v + element z w := by
  refine Lambda.ext ((gmLie qbarPt).injective ?_) rfl
  rw [element_log, Lambda.log_add, map_add, element_log, element_log]
  simp only [Pi.add_apply, Int.cast_add]
  ring

lemma element_surjective : Function.Surjective (element z) := by
  intro x
  have h : Complex.exp (gmLie qbarPt x.log - (x.u (0 : Fin 1) : ℂ) * z) = 1 := by
    rw [Complex.exp_sub]
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr ((exp_iff z _ _).mp x.exp_log)
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨![n,x.u (0 : Fin 1)], Lambda.ext ((gmLie qbarPt).injective ?_) ?_⟩
  · rw [element_log]
    exact (sub_eq_iff_eq_add.mp hn).symm
  · funext (i : Fin 1)
    rw [element_u, Subsingleton.elim i 0]
    rfl

lemma element_injective : Function.Injective (element z) := by
  intro v w h
  have h1 : v 1 = w 1 := by
    rw [← element_u z v (0 : Fin 1), ← element_u z w (0 : Fin 1), h]
  have h0 := element_log z v
  rw [h1,h,element_log,add_left_inj] at h0
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact_mod_cast mul_right_cancel₀ tatePeriod_ne_zero h0.symm
  · exact h1

def integerEquiv : (Fin 2 → ℤ) ≃ₗ[ℤ] (motive z).Lattice :=
  LinearEquiv.ofBijective (AddMonoidHom.mk' _ (element_add z)).toIntLinearMap
    ⟨element_injective z,element_surjective z⟩

def bMap : (motive z).Betti ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  ((integerEquiv z).symm.baseChange ℤ ℚ _ _).trans
    (IsBaseChange.pi _ (fun _ : Fin 2 => IsBaseChange.linearMap ℤ ℚ)).equiv

lemma bMap_element (v : Fin 2 → ℤ) :
    bMap z (1 ⊗ₜ element z v) = (fun i => (v i : ℚ)) := by
  change bMap z (1 ⊗ₜ integerEquiv z v) = _
  rw [bMap, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply, IsBaseChange.equiv_tmul, one_smul]
  rfl

lemma coord_lift_zero (x : (motive z).Lattice) :
    coord qbarPt ((ext z).lift qbarPt x) 0 = gmLie qbarPt x.log :=
  congrArg (gmLie qbarPt) ((ext z).d_lift x)

lemma ga_exp (w : (GaGroup qbar).Lie qbarPt) :
    gaPt qbarPt ((GaGroup qbar).exp qbarPt w) = gaLie qbarPt w :=
  (gaCoords qbar).val_exp w ()

lemma coord_lift_one (x : (motive z).Lattice) :
    coord qbarPt ((ext z).lift qbarPt x) 1 = (x.u (0 : Fin 1) : ℂ) := by
  let G := (GmGroup qbar).prod (GaGroup qbar)
  have h : G.exp qbarPt ((ext z).lift qbarPt x) = G.ratMap qbarPt ((ext z).u x.u) :=
    (ext z).exp_lift x
  rw [coord_one, ← ga_exp, ← pt_exp, h, pt_ratMap, gaPt_ratMap, val_snd, map_intCast]

lemma coord_lift_element (v : Fin 2 → ℤ) :
    coord qbarPt ((ext z).lift qbarPt (element z v)) =
      (kummer z).P.val *ᵥ (fun i => (v i : ℂ)) := by
  rw [kummer_P]
  ext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [coord_lift_zero, element_log]
    simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  · rw [coord_lift_one, element_u]
    simp [mulVec, dotProduct, Fin.sum_univ_two]

lemma balanced : (ext z).Balanced qbarPt := by
  let e := ((integerEquiv z).symm.baseChange ℤ ℂ _ _).trans
    (IsBaseChange.pi _ (fun _ : Fin 2 => IsBaseChange.linearMap ℤ ℂ)).equiv
  let p := (e.trans (glLinear (kummer z).P)).trans (coord qbarPt).symm
  rw [OneMotive.VecExt.balanced_iff_lift]
  apply IsBaseChange.of_equiv p
  intro x
  obtain ⟨v,rfl⟩ := (integerEquiv z).surjective x
  unfold p e
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply, IsBaseChange.equiv_tmul,
    one_smul, glLinear_apply, LinearEquiv.symm_apply_eq]
  exact (coord_lift_element z v).symm

variable [UVETheory]

@[implicit_reducible] def frame : (motive z).Frame (Fin 2) where
  E := ext z
  univ := ((ext z).universal_iff_balanced qbarPt).mpr (balanced z)
  B := bMap z
  D := dBasis

lemma vec_element (v : Fin 2 → ℤ) :
    (frame z).vec (element z v) = fun i => (v i : ℂ) := by
  ext
  rw [OneMotive.Frame.vec_apply]
  change ((bMap z _ _ : ℚ) : ℂ) = _
  rw [bMap_element, Rat.cast_intCast]

lemma W : (frame z).W (-1) = (frame z).W (-2) := by
  apply le_antisymm _ (frame z).W_step
  rw [OneMotive.Frame.W_neg_one, OneMotive.Frame.W_neg_two]
  refine Submodule.span_mono (Set.image_mono (fun x hx => ⟨hx, ?_⟩))
  have hp : (motive z).semi.p = 0 := rfl
  rw [hp]; simp

lemma P_vec (x : (motive z).Lattice) :
    (kummer z).P.val *ᵥ (frame z).vec x =
      coord qbarPt ((ext z).lift qbarPt x) := by
  obtain ⟨v,rfl⟩ := element_surjective z x
  rw [vec_element, coord_lift_element]

lemma P_W {x : Fin 2 → ℂ} (hx : x ∈ (frame z).W (-1)) :
    ((kummer z).P.val *ᵥ x) 1 = 0 := by
  rw [OneMotive.Frame.W_neg_one] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,(hx : x.u = 0),rfl⟩ := hx
    rw [P_vec, coord_lift_one, hx]
    simp
  | zero => simp
  | add => simp [mulVec_add, *]
  | smul => simp [mulVec_smul, *]

lemma period (x : Fin 2 → ℂ) :
    ((kummer z).P.val *ᵥ x) 0 = gmLie qbarPt ((frame z).period x) := by
  induction x using (frame z).vec_isBaseChange.inductionOn with
  | tmul => rw [P_vec, coord_lift_zero, OneMotive.Frame.period_vec]
  | add => simp [mulVec_add, *]
  | smul => simp [mulVec_smul, *]

lemma W_piece : (frame z).W (-1) ≤ (frame z).mhs.piece (-1,-1) := by
  intro x hx
  rw [W] at hx
  have ht : (frame z).mhs.F (-1) = ⊤ := by
    change (frame z).F (-1) = ⊤
    simp [OneMotive.Frame.F]
  exact ⟨⟨hx, by simp [ht]⟩, Submodule.mem_sup_left ⟨hx, by simp [ht]⟩⟩

lemma F_piece : (frame z).F 0 ≤ (frame z).mhs.piece (0,0) := by
  intro x hx
  have hw : (frame z).mhs.W 0 = ⊤ := by
    change (frame z).W 0 = ⊤
    simp [OneMotive.Frame.W]
  refine ⟨⟨by simp [hw], hx⟩, ?_⟩
  have hs := congrArg conjSub (frame z).W_F_zero
  rw [map_sup, OneMotive.Frame.conj_W, W, map_top, sup_comm] at hs
  obtain ⟨y,hy,w,hw',rfl⟩ := Submodule.mem_sup.mp (hs.ge (Submodule.mem_top (x := x)))
  refine Submodule.mem_sup.mpr ⟨y,⟨by simp [hw], hy⟩,w,?_,rfl⟩
  refine Submodule.mem_iSup_of_mem (-2) (Submodule.mem_iSup_of_mem (by decide) ⟨hw', ?_⟩)
  change w ∈ conjSub ((frame z).F (-1))
  simp [OneMotive.Frame.F]

variable [DeligneForOne]

lemma T : (kummer z).T = (frame z).mhs.action := by
  funext t
  let P := (kummer z).P
  let D := gradeUnit (TMatrix.step 0 z).deg ((t.1 * t.2)⁻¹)
  change P⁻¹ * D * P = _
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  refine mulVec_injective (funext fun v => ?_)
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp
    ((frame z).W_F_zero.ge (Submodule.mem_top (x := v)))
  rw [mulVec_add, mulVec_add]
  congr 1
  · have he := mem_hodgeSpace.mp (DeligneForOne.action _ _ (W_piece z hx)) t
    rw [← mulVec_mulVec, ← mulVec_mulVec, he, mulVec_smul]
    ext i
    rw [show D.val = _ from gradeUnit_val _, mulVec_diagonal, Pi.smul_apply]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · simp [TMatrix.step_deg, hodgeChar_apply, mul_comm]
    · rw [P_W z hx, mul_zero, smul_zero]
  · have he := mem_hodgeSpace.mp (DeligneForOne.action _ _ (F_piece z hy)) t
    rw [← mulVec_mulVec, ← mulVec_mulVec, he, mulVec_smul]
    ext i
    rw [show D.val = _ from gradeUnit_val _, mulVec_diagonal, Pi.smul_apply]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [period, (frame z).mem_F_zero.mp hy, map_zero, mul_zero, smul_zero]
    · simp [TMatrix.step_deg, hodgeChar_apply]

lemma model : (frame z).Model (kummer z) := by
  refine (frame z).model_iff.mpr ⟨T z, fun x => ?_⟩
  rw [P_vec, coord_eq]
  exact LinearEquiv.symm_apply_apply _ _

end OAI.NumberTheory.Transcendence.MixedTate.KummerMotive

namespace OAI.NumberTheory.Transcendence.MixedTate

theorem OneKummerTheory.assemblyStep [AGp.ExpTheory] [UVETheory] [Groups.DeligneForOne] :
    OneKummerTheory where
  motive h := ⟨_, (KummerMotive.model ⟨_,h⟩).realizes⟩

end OAI.NumberTheory.Transcendence.MixedTate
