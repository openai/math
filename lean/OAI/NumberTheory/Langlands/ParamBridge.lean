module

public import OAI.NumberTheory.Langlands.BridgeDefs
public import OAI.NumberTheory.Langlands.WD.ClassTwist
import OAI.NumberTheory.Langlands.Param.Sp
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.Clebsch
import OAI.NumberTheory.Langlands.ComplexOps

/-!
# The semisimplified parameter of a Weil–Deligne pair
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']

namespace FRep

variable {X : FRep ℂ W} (hx : X.OpenKer)

theorem toParam_normTwist (a : ℂ) :
    (X.normTwist a).toParam (hx.normTwist a).isContinuous =
      (X.toParam hx.isContinuous).twist a := by
  apply Param.ext
  funext g
  have hq : (0 : ℝ) < q W := by exact_mod_cast Nat.zero_lt_of_lt (one_lt_q (W := W))
  have hne : (q W : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [char_toParam, Param.char_twist, char_toParam, char_normTwist, time_eq,
    Complex.cpow_def_of_ne_zero hne, Complex.ofReal_mul, Complex.ofReal_log hq.le]
  push_cast
  ring_nf

end FRep

namespace WD

variable (D D' : WD ℂ W)

theorem multSp_toParam (m : ℕ) :
    D.toParam.multSp m =
      ((D.top m).toParam (D.openKer_top m).isContinuous).twist ((m : ℂ) / 2) := by
  simp only [toParam, Param.multSp_sum_sp, Finset.mem_range]
  split
  · rfl
  next h =>
    symm
    rw [← Param.dim_eq_zero_iff, Param.dim_twist, FRep.dim_toParam]
    exact D.dim_top_large (not_lt.mp h)

private theorem multSp_center (m : ℕ) :
    D.toParam.multSp m =
      (D.centerTop m).toParam (D.openKer_centerTop m).isContinuous :=
  (D.multSp_toParam m).trans (FRep.toParam_normTwist (D.openKer_top m) _).symm

@[simp] theorem dim_toParam : D.toParam.dim = D.r.dim := by
  rw [toParam, Param.dim_sum, ← Fin.sum_univ_eq_sum_range]
  simp only [Param.dim_sp, Param.dim_twist, FRep.dim_toParam, mul_comm _ (_ + 1)]
  exact D.sum_length_dim_top D.N_pow_dim

theorem toParam_eq_iff :
    D.toParam = D'.toParam ↔ D.fss.Iso D'.fss := by
  have e : D.toParam = D'.toParam ↔
      ∀ m, D.toParam.multSp m = D'.toParam.multSp m :=
    ⟨fun h _ => by rw [h], Param.ext_multSp⟩
  rw [e, iso_fss_iff_top]
  refine forall_congr' fun m => ?_
  rw [multSp_toParam, multSp_toParam, Param.twist_inj, Param.ext_iff, FRep.char_toParam,
    FRep.char_toParam, (FRep.semisimple_fss _).iso_iff_char_eq (FRep.semisimple_fss _),
    FRep.char_fss, FRep.char_fss]

theorem Iso.toParam {D D' : WD ℂ W} (h : D.Iso D') :
    D.toParam = D'.toParam :=
  (toParam_eq_iff ..).mpr h.fss

@[simp] theorem toParam_fss : D.fss.toParam = D.toParam := by
  rw [toParam_eq_iff, fss_idem]

@[simp] theorem toParam_zero : (0 : WD ℂ W).toParam = 0 := by
  rw [← Param.dim_eq_zero_iff, dim_toParam, r_zero, FRep.dim_zero]

theorem toParam_prod : (D.prod D').toParam = D.toParam + D'.toParam := by
  refine Param.ext_multSp fun m => ?_
  rw [Param.multSp_add, multSp_center, multSp_center, multSp_center, ← FRep.toParam_prod]
  exact (centerTop_prod ..).toParam _ _

theorem toParam_pi {ι : Type} [Fintype ι] (X : ι → WD ℂ W) :
    (pi X).toParam = ∑ i, (X i).toParam := by
  refine Param.ext_multSp fun m => ?_
  simp only [Param.multSp_sum, multSp_center]
  exact ((centerTop_pi ..).toParam _ _).trans (FRep.toParam_pi _)

theorem toParam_centered (X : FRep ℂ W) (hx : X.OpenKer) (m : ℕ) :
    (centered X hx m).toParam = (X.toParam hx.isContinuous).sp m := by
  refine Param.ext_multSp fun n => ?_
  rw [multSp_center, Param.multSp_sp]
  have e := centerTop_centered_ite X hx m n
  by_cases hm : m = n
  · rw [ite_eq_left hm]
    rw [ite_eq_left hm.symm] at e
    exact e.toParam _ _
  · rw [ite_eq_right hm, ← FRep.toParam_zero]
    rw [ite_eq_right (Ne.symm hm)] at e
    exact e.toParam _ _

theorem toParam_ofZero (X : FRep ℂ W) (hx : X.OpenKer) :
    (ofZero X hx).toParam = (X.toParam hx.isContinuous).sp 0 :=
  (centered_zero X hx).symm.toParam.trans (toParam_centered ..)

@[simp] theorem toParam_one : (1 : WD ℂ W).toParam = 1 := by
  rw [show (1 : WD ℂ W) = ofZero 1 FRep.openKer_one from rfl, toParam_ofZero,
    FRep.toParam_one, Param.one_sp_zero]

theorem toParam_dual : D.dual.toParam = D.toParam.dual := by
  refine Param.ext_multSp fun m => ?_
  rw [Param.multSp_dual, multSp_center, multSp_center, ← FRep.toParam_dual]
  exact (centerTop_dual ..).toParam _ _

theorem toParam_comp (f : W' →ₜ* W) (hf : Compatible f.toMonoidHom) :
    (D.comp f.toMonoidHom hf).toParam =
      D.toParam.comp (f.prodMap (.id _)) := by
  refine Param.ext_multSp fun m => ?_
  rw [Param.multSp_comp, multSp_center, multSp_center, ← FRep.toParam_comp, Param.ext_iff,
    FRep.char_toParam, FRep.char_toParam, centerTop_comp]
  rfl

theorem toParam_twist (a : ℂ) : (D.twist a).toParam = D.toParam.twist a := by
  refine Param.ext_multSp fun m => ?_
  rw [Param.multSp_twist, multSp_center, multSp_center, ← FRep.toParam_normTwist,
    Param.ext_iff, FRep.char_toParam, FRep.char_toParam, centerTop_twist]
  exact D.openKer_centerTop m

theorem toParam_string (X : FRep ℂ W) (hx : X.OpenKer) (m : ℕ) :
    (string X hx m).toParam =
      ((X.toParam hx.isContinuous).twist ((m : ℂ) / 2)).sp m := by
  rw [string_eq_centered, toParam_centered, FRep.toParam_normTwist hx]

theorem toParam_of_N_eq_zero (h : D.N = 0) :
    D.toParam = (D.r.toParam D.openKer.isContinuous).sp 0 := by
  rw [(D.iso_string_zero h).toParam, toParam_string]
  simp

/-- Reduce additive comparisons invariant under Frobenius semisimplification
to centered strings. -/
@[elab_as_elim]
theorem centered_induction {motive : WD ℂ W → Prop} (D : WD ℂ W)
    (congr : ∀ A B : WD ℂ W, A.fss.Iso B.fss → motive B → motive A)
    (pi : ∀ {ι : Type} [Fintype ι] (X : ι → WD ℂ W), (∀ i, motive (X i)) → motive (pi X))
    (centered : ∀ (X : FRep ℂ W) hx m, motive (centered X hx m)) :
    motive D := by
  have e := (D.split_fss.iso_centered D.fss.N_pow_dim).fss
  rw [fss_idem] at e
  exact congr D _ e (pi _ (fun _ => centered _ _ _))

theorem toParam_tensor : (D.tensor D').toParam = D.toParam * D'.toParam := by
  induction D using centered_induction with
  | congr A B h ih =>
    rw [(toParam_eq_iff ..).mpr h, ← ih, toParam_eq_iff, fss_tensor, fss_tensor]
    exact h.tensor (.refl _)
  | pi X ih =>
    rw [(pi_tensor D' X).toParam, toParam_pi, toParam_pi, Finset.sum_mul]
    simp only [ih]
  | centered X hx m =>
    induction D' using centered_induction with
    | congr A B h ih =>
      rw [(toParam_eq_iff ..).mpr h, ← ih, toParam_eq_iff, fss_tensor, fss_tensor]
      exact Iso.tensor (.refl _) h
    | pi Y ih =>
      rw [(tensor_pi ..).toParam, toParam_pi, toParam_pi, Finset.mul_sum]
      simp only [ih]
    | centered Y hy n =>
      rw [(tensor_centered_centered ..).toParam, toParam_pi, toParam_centered,
        toParam_centered, Param.sp_mul_sp, ← Fin.sum_univ_eq_sum_range,
        ← FRep.toParam_tensor]
      simp only [toParam_centered]

@[simp] theorem toParam_cl : D.cl.toParam = D.toParam := D.out_cl.toParam

namespace Class

variable (x y : Class ℂ W)

theorem toParam_eq_iff :
    x.toParam = y.toParam ↔ x.fss = y.fss := by
  cases x; cases y
  rw [toParam_cl, toParam_cl, WD.toParam_eq_iff, ← cl_fss, ← cl_fss, cl_eq_iff]

@[simp] theorem toParam_fss : x.fss.toParam = x.toParam :=
  (toParam_eq_iff ..).mpr (fss_fss ..)

theorem Fss.toParam_inj {x y : Class ℂ W} (hx : x.Fss) (hy : y.Fss) :
    x.toParam = y.toParam ↔ x = y := by
  rw [toParam_eq_iff, (fss_eq_self _).mpr hx, (fss_eq_self _).mpr hy]

@[simp] theorem dim_toParam : x.toParam.dim = x.r.dim := by
  cases x
  simp

@[simp] theorem toParam_zero : (0 : Class ℂ W).toParam = 0 :=
  (toParam_cl 0).trans WD.toParam_zero

@[simp] theorem toParam_one : (1 : Class ℂ W).toParam = 1 :=
  (toParam_cl 1).trans WD.toParam_one

@[simp] theorem toParam_add : (x + y).toParam = x.toParam + y.toParam := by
  cases x; cases y
  rw [← cl_prod, toParam_cl, toParam_prod, toParam_cl, toParam_cl]

@[simp] theorem toParam_mul : (x * y).toParam = x.toParam * y.toParam := by
  cases x; cases y
  rw [← cl_tensor, toParam_cl, toParam_tensor, toParam_cl, toParam_cl]

/-- The semiring hom for `toParam`. -/
def toParamHom : Class ℂ W →+* Param (W × SU2) where
  toFun x := x.toParam
  map_one' := toParam_one
  map_mul' := toParam_mul
  map_zero' := toParam_zero
  map_add' _ _ := toParam_add ..

@[simp] theorem toParamHom_apply (x : Class ℂ W) : toParamHom x = x.toParam := rfl

@[simp] theorem toParam_sum {ι : Type*} (s : Finset ι) (p : ι → Class ℂ W) :
    (∑ i ∈ s, p i).toParam = ∑ i ∈ s, (p i).toParam :=
  map_sum toParamHom p s

@[simp] theorem toParam_multiset_sum (s : Multiset (Class ℂ W)) :
    s.sum.toParam = (s.map (·.toParam)).sum :=
  map_multiset_sum toParamHom s

@[simp] theorem toParam_nsmul (n : ℕ) (x : Class ℂ W) :
    (n • x).toParam = n • x.toParam :=
  map_nsmul toParamHom n x

@[simp] theorem toParam_dual : x.dual.toParam = x.toParam.dual := by
  cases x
  rw [← cl_dual, toParam_cl, WD.toParam_dual, toParam_cl]

theorem toParam_twist (a : ℂ) : (x.twist a).toParam = x.toParam.twist a := by
  cases x
  rw [← cl_twist, toParam_cl, WD.toParam_twist, toParam_cl]

theorem toParam_comp (f : W' →ₜ* W) (hf : Compatible f.toMonoidHom) :
    (x.comp f.toMonoidHom hf).toParam =
      x.toParam.comp (f.prodMap (.id _)) := by
  cases x
  rw [← cl_comp, toParam_cl, WD.toParam_comp, toParam_cl]

end Class
end WD

namespace Param

/-! ### The inverse over totally disconnected Weil groups -/

variable [TotallyDisconnectedSpace W] (P Q : Param (W × SU2))

@[simp] theorem toParam_wd : P.wd.toParam = P := by
  rw [wd, WD.toParam_cl, WD.toParam_pi]
  simp only [WD.toParam_centered, toParam_rep]
  simpa only [← Fin.sum_univ_eq_sum_range] using P.sum_sp_multSp

theorem Fss_wd : P.wd.Fss := by
  rw [wd, WD.Fss_cl, WD.fss_pi_iff]
  simp only [WD.fss_centered_iff, semisimple_rep, implies_true]

@[simp] theorem fss_wd : P.wd.fss = P.wd :=
  (WD.Class.fss_eq_self _).mpr P.Fss_wd

@[simp] theorem _root_.OAI.NumberTheory.Langlands.WD.Class.wd_toParam (x : WD.Class ℂ W) :
    x.toParam.wd = x.fss := by
  have e := (WD.Class.toParam_eq_iff ..).mp x.toParam.toParam_wd
  rwa [fss_wd] at e

@[simp] theorem _root_.OAI.NumberTheory.Langlands.WD.wd_toParam (D : WD ℂ W) :
    D.toParam.wd = D.fss.cl := by
  rw [← WD.toParam_cl, WD.Class.wd_toParam, WD.cl_fss]

theorem wd_eq_fss_iff (x : WD.Class ℂ W) :
    P.wd = x.fss ↔ P = x.toParam := by
  rw [← fss_wd, ← WD.Class.toParam_eq_iff, toParam_wd]

@[simp] theorem dim_wd : P.wd.r.dim = P.dim := by
  rw [← WD.Class.dim_toParam, toParam_wd]

theorem wd_injective : Function.Injective (fun P : Param (W × SU2) => P.wd) :=
  Function.LeftInverse.injective toParam_wd

@[simp] theorem wd_inj : P.wd = Q.wd ↔ P = Q := wd_injective.eq_iff

@[simp] theorem wd_zero : (0 : Param (W × SU2)).wd = 0 := by
  simpa using ((0 : Param (W × SU2)).wd_eq_fss_iff 0)

@[simp] theorem wd_one : (1 : Param (W × SU2)).wd = 1 := by
  simpa using ((1 : Param (W × SU2)).wd_eq_fss_iff 1)

@[simp] theorem wd_add : (P + Q).wd = P.wd + Q.wd := by
  simpa using (P + Q).wd_eq_fss_iff (P.wd + Q.wd)

@[simp] theorem wd_mul : (P * Q).wd = P.wd * Q.wd := by
  simpa using (P * Q).wd_eq_fss_iff (P.wd * Q.wd)

/-- The semiring hom for `wd`. -/
def wdHom : Param (W × SU2) →+* WD.Class ℂ W where
  toFun x := x.wd
  map_one' := wd_one
  map_mul' := wd_mul
  map_zero' := wd_zero
  map_add' _ _ := wd_add ..

@[simp] theorem wdHom_apply (x : Param (W × SU2)) : wdHom x = x.wd := rfl

@[simp] theorem wd_sum {ι : Type*} (s : Finset ι) (p : ι → Param (W × SU2)) :
    (∑ i ∈ s, p i).wd = ∑ i ∈ s, (p i).wd :=
  map_sum wdHom p s

@[simp] theorem wd_multiset_sum (s : Multiset (Param (W × SU2))) :
    s.sum.wd = (s.map (·.wd)).sum :=
  map_multiset_sum wdHom s

@[simp] theorem wd_nsmul (n : ℕ) (x : Param (W × SU2)) :
    (n • x).wd = n • x.wd :=
  map_nsmul wdHom n x

@[simp] theorem wd_dual : P.dual.wd = P.wd.dual := by
  simpa [WD.Class.fss_dual] using P.dual.wd_eq_fss_iff P.wd.dual

theorem wd_twist (a : ℂ) : (P.twist a).wd = P.wd.twist a := by
  have e := ((P.twist a).wd_eq_fss_iff (P.wd.twist a)).mpr
    (by rw [WD.Class.toParam_twist, toParam_wd])
  simpa only [WD.Class.twist, WD.Class.fss_unram, fss_wd] using e

theorem wd_comp [TotallyDisconnectedSpace W'] (f : W' →ₜ* W) (hf : Compatible f.toMonoidHom) :
    (P.comp (f.prodMap (.id _))).wd = P.wd.comp f.toMonoidHom hf := by
  have e := (P.comp (f.prodMap (.id _))).wd_eq_fss_iff (P.wd.comp f.toMonoidHom hf)
  rw [WD.Class.toParam_comp, toParam_wd, WD.Class.fss_comp, fss_wd] at e
  exact e.mpr rfl

theorem wd_sp (A : Param W) (m : ℕ) :
    (A.sp m).wd = (WD.centered A.rep A.openKer_rep m).cl := by
  have h : (WD.centered A.rep A.openKer_rep m).Fss := by simp [semisimple_rep]
  have e := WD.wd_toParam (WD.centered A.rep A.openKer_rep m)
  rwa [WD.toParam_centered, toParam_rep, h.fss_eq] at e

end Param
end OAI.NumberTheory.Langlands
