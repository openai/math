module

public import OAI.NumberTheory.Langlands.Price.LiftActions
public import OAI.NumberTheory.Langlands.Price.Lift.FrameDef
public import OAI.NumberTheory.Langlands.Price.HoloOn.HoloDef
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Radial form of complementary frame

For each Lift T, realize the operator T + c T̄ for c in the unit disk.
Then build the disk filling for phase comparison.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Lift

open Filter Topology Metric CategoryTheory
open scoped ComplexConjugate

variable {C D E F : TriCat.{0}} (T : Lift C D)
  {c : ℂ}

lemma bar_charge {W} (w : IsCharge W) : IsCharge (T.barLin W) :=
  bar_isCharge (T.isCharge (bar_isCharge w))

lemma Respects.barLin {T : Lift C D} {U : Lift E F} {f g}
    (h : T.Respects U f g) {W} (w : IsCharge W) :
    T.barLin (W ∘ f.obj) = (U.barLin W) ∘ g.obj := by
  change barCharge (T.lin (barCharge W ∘ f.obj)) = _
  rw [h.lin (bar_isCharge w)]
  rfl

variable [Deformation]

/-- Recovering T̄ by two evaluations on sheared inputs. -/
private lemma bar_shear (P : Com C) (X) :
    T.barLin P.1.Z X = conj ((T.run (P.shear (1/2))).1.Z X -
      (T.run (P.shear (-(1/2)))).1.Z X) := by
  have u : ‖(1/2 : ℂ)‖ < 1 := by norm_num
  rw [T.charge,T.charge,P.shear_charge u,P.shear_charge (by rwa [norm_neg])]
  change conj (T.lin (barCharge P.1.Z) X) = _
  congr 1
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma shear_close (P : Com C) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ d, (T.run (P.shear a)).1.Close (T.run (P.shear b)).1 d :=
  exists_close (convex_ball (0:ℂ) 1).isPreconnected
    ((continuous_subtype_val.comp T.continuous).comp_continuousOn P.continuousOn_shear)
    (x := a) (y := b) (by simpa [mem_ball]) (by simpa [mem_ball])

/-- Conjugate charges are jointly continuous as bounded functions. -/
private lemma op_bar {A : Type*} [TopologicalSpace A] {s : Set A}
    {T : A → Lift C D} (v : VariesOn T s) {P : A → Com C}
    (t : ContinuousOn P s) {x} (hx : x ∈ s) :
    ((T x).run (P x)).1.OpLimit (𝓝[s] x)
      (fun i => (T i).barLin (P i).1.Z) ((T x).barLin (P x).1.Z) := by
  let q z i := ((T i).run ((P i).shear z)).1
  have k (z : ℂ) (hz : ‖z‖ < 1) : ((T x).run (P x)).1.OpLimit (𝓝[s] x)
      (fun i => (q z i).Z) ((q z x).Z) := by
    have c : ContinuousOn (q z) s :=
      continuous_subtype_val.comp_continuousOn (v.run
        (fun i hi => Com.tendsto_shear hz (t i hi) tendsto_const_nhds))
    obtain ⟨_,d⟩ := (T x).shear_close (P x) (a := 0) (by simp) hz
    rw [Com.shear_zero] at d
    exact (OpLimit.charge (c x hx)).close d
  have u := ((k (1/2) (by norm_num)).add ((k (-(1/2)) (by norm_num)).mul
    (tendsto_const_nhds (x := (-1:ℂ))))).conjugate
  exact u.congr (Eventually.of_forall (fun i X => by
    rw [bar_shear, neg_one_mul, ← sub_eq_add_neg]))
    (fun X => by rw [bar_shear, neg_one_mul, ← sub_eq_add_neg])

variable [LinearDisk]

lemma bar_unit (P : Com C) :
    (T.run P).1.UnitCharge (T.barLin P.1.Z) :=
  (T.unit P P.1.unit_Z.bar).bar

private lemma continuous_radial {A : Type*} [TopologicalSpace A] {s : Set A}
    {T : A → Lift C D} (v : VariesOn T s) {P : A → Com C}
    (t : ContinuousOn P s) {c : A → ℂ}
    (hc : ContinuousOn c s) (h : ∀ x ∈ s, ‖c x‖ < 1) :
    ContinuousOn (fun x => ((T x).run (P x)).disk ((T x).barLin (P x).1.Z) (c x)) s :=
  fun x hx => ((T x).bar_unit _).tendsto_disk (h x hx)
    (Eventually.of_forall (fun i => (T i).bar_unit _))
    (v.run t x hx) (op_bar v t hx) (hc x hx)

def radial (c : ℂ) : Lift C D :=
  if h : ‖c‖ < 1 then {
    lin := T.lin + c • T.barLin
    isCharge := by
      intro W w A X B t
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul,T.isCharge w t,T.bar_charge w t]
      ring
    run := fun P => (T.run P).disk (T.barLin P.1.Z) c
    continuous := continuousOn_univ.mp
      (continuous_radial (T.variesOn_const _) continuousOn_id continuousOn_const (fun _ _ => h))
    charge P := by
      rw [(T.bar_unit _).disk_charge h,T.charge]
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
  } else T

lemma radial_lin (h : ‖c‖ < 1) :
    (T.radial c).lin = T.lin + c • T.barLin := by simp [radial,h]

lemma radial_run (h : ‖c‖ < 1) (P) :
    (T.radial c).run P = (T.run P).disk (T.barLin P.1.Z) c := by simp [radial,h]

lemma radial_zero : T.radial 0 = T := by
  apply Lift.ext
  · rw [radial_lin _ (by simp),zero_smul,add_zero]
  · funext P
    rw [radial_run _ (by simp),(T.bar_unit _).disk_zero]

lemma radial_varies {A : Type*} [TopologicalSpace A] {s : Set A}
    {T : A → Lift C D} (v : VariesOn T s) {c : A → ℂ}
    (hc : ContinuousOn c s) (h : ∀ x ∈ s, ‖c x‖ < 1) :
    VariesOn (fun x => (T x).radial (c x)) s := by
  have v' : VariesOn (fun x : A × Com C => T x.1) (Prod.fst ⁻¹' s) :=
    v.eval (continuous_fst.comp continuous_fst).continuousOn
      continuous_snd.continuousOn (fun _ k => k)
  exact (continuous_radial v' continuous_snd.continuousOn
    (hc.comp continuous_fst.continuousOn (fun _ k => k)) (fun _ k => h _ k)).congr
      (fun x k => radial_run _ (h x.1 k) x.2)

/-! ### Disk filling

Shear the input by rw, |w| ≤ 1, |c| < r < 1. We deform the output
by adding

  (c/r) conjugate (T.lin (r Z̄ + w̄ Z))

which is linear in w, and allowed by contraction applied to the sheared
input. On the boundary this update is a shear of the output by cw/r.
-/


variable {r : ℝ} {w : ℂ}

private def update (P : Com C) (r : ℝ) (w : ℂ) : D → ℂ :=
  (r : ℂ) • T.barLin P.1.Z + w • barCharge (T.lin P.1.Z)

def canvas (P : Com C) (c : ℂ) (r : ℝ) (w : ℂ) : Com D :=
  (T.run (P.shear (r*w))).disk (T.update P r w) (c/r)

omit [Deformation] [LinearDisk] in
private lemma norm_ratio (h : ‖c‖ < r) : ‖c/r‖ < 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ((norm_nonneg _).trans h.le)]
  exact (div_lt_one ((norm_nonneg _).trans_lt h)).mpr h

omit [Deformation] [LinearDisk] in
private lemma norm_rw (r0 : 0 ≤ r) (r1 : r < 1) (hw : ‖w‖ ≤ 1) : ‖(r:ℂ)*w‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r0]
  exact (mul_le_of_le_one_right r0 hw).trans_lt r1

omit [Deformation] [LinearDisk] in
private lemma swap_norm (z : ℂ) (r0 : 0 ≤ r) (r1 : r < 1) (hw : ‖w‖ ≤ 1) :
    ‖(r:ℂ) * conj z + conj w * z‖ ≤ ‖z + ((r:ℂ)*w) * conj z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have ident :
      ‖z + ((r:ℂ)*w) * conj z‖ ^ 2 - ‖(r:ℂ) * conj z + conj w * z‖ ^ 2 =
      ‖z‖ ^ 2 * (1-r^2) * (1-‖w‖^2) := by
    simp only [Complex.sq_norm]
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_pow,
      ← Complex.mul_conj, map_add,map_mul,Complex.conj_ofReal,RCLike.conj_conj]
    ring
  rw [← sub_nonneg,ident]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (by nlinarith [norm_nonneg w])

private lemma update_unit (P : Com C) (r0 : 0 ≤ r) (r1 : r < 1) (hw : ‖w‖ ≤ 1) :
    (T.run (P.shear (r*w))).1.UnitCharge (T.update P r w) := by
  let V := (r:ℂ) • barCharge P.1.Z + conj w • P.1.Z
  have u : (P.shear (r*w)).1.UnitCharge V := by
    constructor
    · intro A X B t
      dsimp [V,barCharge]
      rw [P.1.add t,map_add]
      ring
    · intro X
      refine (swap_norm (P.1.Z X) r0 r1 hw).trans ?_
      have e := (P.shear (r*w)).1.norm_Z_le_mass X
      rw [Com.shear_charge _ (norm_rw r0 r1 hw)] at e
      exact e
  have e : T.update P r w = barCharge (T.lin V) := by
    funext X
    simp only [update,V,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,barCharge_apply,
      map_mul,Complex.conj_ofReal,RCLike.conj_conj]
    rfl
  rw [e]
  exact (T.unit _ u).bar

omit [Deformation] [LinearDisk] in
private lemma disk_eq (P : Com D) {U V : D → ℂ} {a b : ℂ}
    (e : ∀ X, a * U X = b * V X) :
    P.disk U a = P.disk V b := by
  apply Subtype.ext
  change P.1.deform (P.1.Z + a • U) = P.1.deform (P.1.Z + b • V)
  rw [show a • U = b • V by exact funext e]

lemma canvas_zero (P : Com C) (h : ‖c‖ < r) (r1 : r < 1) :
    T.canvas P c r 0 = (T.radial c).run P := by
  rw [canvas,mul_zero,Com.shear_zero,radial_run T (h.trans r1)]
  refine disk_eq _ (fun X => ?_)
  simp only [update,zero_smul,add_zero,Pi.smul_apply,smul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀]
  exact_mod_cast ((norm_nonneg _).trans_lt h).ne'

omit [LinearDisk] in
lemma canvas_edge (P : Com C) (h : ‖c‖ < r) (r1 : r < 1) (hw : ‖w‖ = 1) :
    T.canvas P c r w = (T.run (P.shear (r*w))).shear ((c/r)*w) := by
  have wr := norm_rw ((norm_nonneg _).trans h.le) r1 hw.le
  have n : w * conj w = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hw]; simp
  rw [canvas]
  conv_rhs => rw [Com.shear]
  refine disk_eq _ (fun X => ?_)
  rw [mul_assoc (c/r), T.charge,P.shear_charge wr, map_add,map_smul]
  congr 1
  simp only [update,barLin_apply,barCharge,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,map_add,map_mul,Complex.conj_ofReal]
  rw [mul_add,← mul_assoc w, mul_comm (r:ℂ) (conj w), ← mul_assoc w, n]
  rw [one_mul,add_comm]
  rfl

omit [Deformation] [LinearDisk] in
lemma edge_bounds (h : ‖c‖ < r) (r1 : r < 1) (hw : ‖w‖ = 1) :
    ‖(r:ℂ)*w‖ < 1 ∧ ‖(c/r)*w‖ < 1 := by
  refine ⟨norm_rw ((norm_nonneg _).trans h.le) r1 hw.le, ?_⟩
  rw [norm_mul,hw,mul_one]
  exact norm_ratio h

private lemma canvas_continuous (P : Com C) (h : ‖c‖ < r) (r1 : r < 1) :
    ContinuousOn (T.canvas P c r) (closedBall 0 1) := by
  intro z hz
  have u {w} := T.update_unit (w := w) P ((norm_nonneg _).trans h.le) r1
  have z1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
  have wr := norm_rw ((norm_nonneg _).trans h.le) r1 z1
  let l := 𝓝[closedBall (0:ℂ) 1] z
  have id : Tendsto (fun w => w) l (𝓝 z) := continuousWithinAt_id
  apply (u z1).tendsto_disk (norm_ratio h) _ _ _ tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact u (by simpa [mem_closedBall] using hw)
  · exact T.continuous.continuousAt.tendsto.comp
      (Com.tendsto_shear wr tendsto_const_nhds (tendsto_const_nhds.mul id))
  · obtain ⟨d,close⟩ := T.shear_close P wr (b := 0) (by simp)
    rw [Com.shear_zero] at close
    have a := OpLimit.const l one_pos (by simpa using (T.bar_unit P).bound :
      ∀ X, ‖T.barLin P.1.Z X‖ ≤ 1 * (T.run P).1.mass X)
    have b := OpLimit.const l one_pos (by
      simpa [barCharge_apply, ← T.charge] using (T.run P).1.norm_Z_le_mass :
      ∀ X, ‖barCharge (T.lin P.1.Z) X‖ ≤ 1 * (T.run P).1.mass X)
    exact ((a.mul tendsto_const_nhds).add (b.mul id)).close close

lemma canvas_holo (P : Com C) (h : ‖c‖ < r) (r1 : r < 1) :
    HoloOn (fun w => (T.canvas P c r w).1) (closedBall 0 1) := by
  let a := T.lin P.1.Z + (c / r) • (r : ℂ) • T.barLin P.1.Z
  let b := (r : ℂ) • T.lin (barCharge P.1.Z) + (c / r) • barCharge (T.lin P.1.Z)
  have eq (w : ℂ) (hw : w ∈ closedBall 0 1) :
      (T.canvas P c r w).1.Z = a + w • b := by
    have r0 := (norm_nonneg _).trans h.le
    have w1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall] using hw
    rw [canvas, (T.update_unit P r0 r1 w1).disk_charge (norm_ratio h), T.charge,
      Com.shear_charge _ (norm_rw r0 r1 w1),map_add,map_smul]
    funext X
    simp only [a,b,update,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  constructor
  · exact continuous_subtype_val.comp_continuousOn (T.canvas_continuous _ h r1)
  · intro X
    have d : Differentiable ℂ (fun w : ℂ => a X + w * b X) := by fun_prop
    exact d.differentiableOn.congr (fun w hw => congrFun (eq w hw) X)
  · intro z _
    refine ⟨Submodule.span ℂ {a,b}, ?_, ?_⟩
    · exact Submodule.fg_span (by simp)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [eq w hw]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end OAI.NumberTheory.Langlands.Price.Lift
