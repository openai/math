module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.ThetaOps
import Mathlib.Analysis.Complex.Liouville

/-!
# Section bounds and theta rigidity

The norm of a section relative to a theta frame is periodic after
multiplication by a Gaussian. On nonnegative directions the ratio is
bounded and thus constant along that complex line. This gives the
uniqueness of theta frames and leads to negativity for very ample
bundles.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.AGp.Theta
open Analytic

variable {k : Type} [Field k] {s : (Sp k).pt ℂ} {A : AGp (Sp k)}
    {L M : A.alg.X.Line} (T : A.Theta s L)

/-- An algebraic section as function in a theta frame. -/
def ratio (f : A.alg.X.Raw) (z : A.Lie s) : ℂ :=
  (A.exp s z).val.eval f / (T.p z).val

lemma hol_ratio {f : A.alg.X.Raw} (hf : L.Reg f) (z) :
    HolAt (T.ratio f) z :=
  (T.hol z).ratio_reg (hf _)

/-- Gaussian normalization factor (log). -/
def g (z : A.Lie s) : ℝ := (T.H z z).re / 2

lemma g_smul (c : ℂ) (v : A.Lie s) :
    T.g (c • v) = ‖c‖^2 * T.g v := by
  rw [g,H_smul,map_smul,smul_eq_mul,← mul_assoc,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul,g,mul_div_assoc]

lemma g_add (z v : A.Lie s) :
    T.g (z+v) = T.g z + T.g v + (T.H v z).re := by
  simp [g]
  rw [← T.symm v z,Complex.conj_re]
  ring

lemma continuous_g : Continuous T.g := by
  let H := (LinearMap.toContinuousLinearMap.toLinearMap.restrictScalars ℝ).comp T.H
  exact (Complex.continuous_re.comp
    (H.continuous_of_finiteDimensional.clm_apply continuous_id)).div_const _

lemma g_shift (z v : A.Lie s) (hv : v ∈ A.lattice s) :
    T.g (z+v) - logU (T.p (z+v)) = T.g z - logU (T.p z) := by
  rw [T.g_add,T.shift _ _ hv,logU_mul,logU_mul,logU_expU,T.abs _ hv]
  unfold g
  ring

variable [ExpTheory]

lemma bound_ratio (h : A.AbVar) {f : A.alg.X.Raw} (hf : L.Reg f) :
    ∃ C, ∀ z, ‖T.ratio f z‖ * Real.exp (T.g z) ≤ C := by
  have := h.compact s
  have hc : Continuous (T.ratio f) :=
    continuous_iff_continuousAt.mpr fun z => (T.hol_ratio hf z).continuousAt
  obtain ⟨C,hC⟩ := (isCompact_periodic
    (hc.norm.mul T.continuous_g.rexp) (by
      intro z v
      simp only [Pi.mul_apply,ratio,norm_div,div_mul_eq_mul_div,mul_div_assoc,← exp_logU,← Real.exp_sub]
      rw [g_shift _ _ _ v.property,map_add,mem_lattice.mp v.property,add_zero])).bddAbove
  exact ⟨C,fun z => hC ⟨z,rfl⟩⟩

lemma ratio_constant (h : A.AbVar) {f : A.alg.X.Raw} (hf : L.Reg f)
    (v : A.Lie s) (hv : 0 ≤ T.g v) :
    T.ratio f v = T.ratio f 0 := by
  obtain ⟨C,hC⟩ := T.bound_ratio h hf
  have hd : Differentiable ℂ (fun c : ℂ => T.ratio f (c • v)) :=
    (show Differentiable ℂ (T.ratio f) from fun z =>
      (T.hol_ratio hf z).analyticAt.differentiableAt).comp (by fun_prop)
  have hb (c : ℂ) : ‖T.ratio f (c • v)‖ ≤ C :=
    le_trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by
      rw [g_smul]; positivity))) (hC (c • v))
  simpa using hd.apply_eq_apply_of_bounded
    ((Metric.isBounded_closedBall (x := (0:ℂ)) (r := C)).subset
     (by rintro _ ⟨c,rfl⟩; simpa using hb c)) 1 0

lemma p_frame_pos (h : A.AbVar) {u : A.alg.X.Rawˣ} (hu : L.Reg u.val)
    (v : A.Lie s) (hv : 0 ≤ T.g v) :
    T.p v = (A.exp s v).val.evalU u / (0 : A.pt s).val.evalU u := by
  have eq := T.ratio_constant h hu v hv
  have e : (A.exp s v).val.evalU u / T.p v = (0 : A.pt s).val.evalU u :=
    Units.ext (by simpa [ratio,T.zero] using eq)
  rw [← e]
  simp

lemma p_frame (h : A.AbVar) {u : A.alg.X.Rawˣ} (hu : L.Reg u.val) (v : A.Lie s) :
    T.p v = (A.exp s v).val.evalU u / (0 : A.pt s).val.evalU u := by
  rcases le_total 0 (T.g v) with hv|hv
  · exact T.p_frame_pos h hu v hv
  · have e := T.inv.p_frame_pos h (u := u⁻¹) hu.inv v (by simpa [g,neg_div] using hv)
    rw [inv_p,map_inv,map_inv,inv_div_inv,← inv_div] at e
    exact inv_injective e

omit [ExpTheory] in
lemma periodic_forces (per : ∀ z, ∀ v ∈ A.lattice s, T.p (z+v) = T.p z)
    (v) (hv : v ∈ A.lattice s) :
    T.p v = 1 ∧ T.H v = 0 := by
  have ev : T.p v = 1 := by simpa [T.zero] using per 0 v hv
  refine ⟨ev,?_⟩
  have all (z) : expU (T.H v z) = 1 := by
    apply mul_left_cancel (a := T.p z * T.p v)
    rw [← T.shift _ _ hv,per _ _ hv,ev,mul_one,mul_one]
  ext1 z
  by_contra hz
  have e := congrArg logU (all ((T.H v z)⁻¹ • z))
  change T.H v z ≠ 0 at hz
  simp [hz] at e

lemma periodic_H_zero (h : A.AbVar) (per : ∀ z, ∀ v ∈ A.lattice s, T.p (z+v) = T.p z) :
    T.H = 0 :=
  LinearMap.ext_on (h.span_lattice s) (fun v hv => (T.periodic_forces per v hv).2)

lemma of_trivial (h : A.AbVar) (iso : L.Isomorphic 1) :
    T.H = 0 ∧ ∀ v ∈ A.lattice s, T.p v = 1 := by
  obtain ⟨u,eu⟩ := LineBundle.isomorphic_iff.mp iso.symm
  rw [mul_one] at eu
  have hu : L.Reg u.val := eu ▸ A.alg.X.reg_principalLine u
  have per (z) (v) (hv : v ∈ A.lattice s) : T.p (z+v) = T.p z := by
    have eq : A.exp s (z + v) = A.exp s z :=
      (map_add (A.exp s) z v).trans
        (congrArg (A.exp s z + ·) (mem_lattice.mp hv) |>.trans (add_zero _))
    exact (T.p_frame h (u := u) hu _).trans
      (congrArg (fun w : A.pt s => w.val.evalU u / (0 : A.pt s).val.evalU u) eq |>.trans
        (T.p_frame h (u := u) hu z).symm)
  exact ⟨T.periodic_H_zero h per,fun v hv => (T.periodic_forces per v hv).1⟩

lemma trivial_iff [AlgebraizeMap] (h : A.AbVar) :
    L.Isomorphic 1 ↔ T.H = 0 ∧ ∀ v ∈ A.lattice s, T.p v = 1 := by
  refine ⟨T.of_trivial h,?_⟩
  rintro ⟨hh,hp⟩
  exact trivial_frame h T.hol fun z v hv => by simp [T.shift z v hv,hh,hp v hv]

variable (U : A.Theta s M)

omit [ExpTheory] in
private lemma iso_div : L.Isomorphic M ↔ (L/M).Isomorphic 1 := by
  rw [lines_iso_iff (X := A.alg),← lineCode_split (X := A.alg),lineCode_div]

lemma of_iso (h : A.AbVar) (iso : L.Isomorphic M) :
    T.H = U.H ∧ ∀ v ∈ A.lattice s, T.p v = U.p v := by
  simpa only [div_H,div_p,sub_eq_zero,div_eq_one] using
    (T.div U).of_trivial h (iso_div.mp iso)

lemma iso_iff [AlgebraizeMap] (h : A.AbVar) :
    L.Isomorphic M ↔ T.H = U.H ∧ ∀ v ∈ A.lattice s, T.p v = U.p v := by
  rw [iso_div,(T.div U).trivial_iff h]
  simp only [div_H,div_p,sub_eq_zero,div_eq_one]

/-- Uniqueness of theta normal form. -/
lemma unique (T' : A.Theta s L) (h : A.AbVar) : T = T' := by
  refine Theta.ext ((T.of_iso T' h (.refl _)).1) ?_
  have reg : (L/L).Reg (1 : A.alg.X.Rawˣ).val := by
    simpa using A.alg.X.reg_principalLine 1
  funext z
  simpa only [div_p, map_one, div_one, div_eq_one] using (T.div T').p_frame h (u := 1) reg z

lemma H_eq (h : A.AbVar) : T.H = A.herm s L := by
  have : Nonempty (A.Theta s L) := ⟨T⟩
  rw [herm,dite_eq_left this,T.unique this.some h]

end OAI.NumberTheory.Transcendence.AGp.Theta
