module

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Differential
public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsNorm
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Arcs
public import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.NumberTheory.Transcendence.Shared.TensorPoly

/-!
# Analytic endpoints

The comparison matrix is locally holomorphic with derivative
given by the connection. Along a ray Taylor transport equals the
formal `drive`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

open Filter Topology
open scoped Matrix.Norms.Operator

variable {p : Pole} {ι : Type} (n : ℕ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {s : ℂ}

namespace Dot

variable {d : Dot p} {w : ℂ}

open Path.Homotopic.Quotient Analytic

lemma continuousAt_go_left (h : d.Sees w) : ContinuousAt d.go w :=
  (continuousAt_go h).comp (continuousAt_const.prodMk continuousAt_id)

lemma branch (d : Dot p) :
    BranchAt (x := p.equiv p.one) (fun d => p.equiv (pt d))
      (fun e => e.path.map (Y := ↑(poleDomain p.punct)) p.equiv) d := by
  intro U hU
  filter_upwards [pathComponentIn_mem_nhds
    ((p.equiv.continuous.comp projection.continuous).continuousAt hU)] with e he
  obtain ⟨q,hq⟩ := he
  refine ⟨(q.map projection.continuous).map p.equiv.continuous, hq, ?_⟩
  let δ : πpath d.pt e.pt := (Path.Homotopic.Quotient.mk q).map projection
  have eq : e.path = d.path.trans δ := by
    rw [show δ = d.link e from proj_path _]
    simp [link]
  rw [eq]
  exact πpath.map_trans d.path δ (Y := ↑(poleDomain p.punct)) p.equiv

def H (d : Dot p) : Words ℂ n := (hol n d.path).val

lemma z_go_near (h : d.Sees w) :
    z ∘ d.go =ᶠ[𝓝 w] id :=
  (eventually_segment_subset p.safe_open h).mono fun _ hv => z_go hv

lemma deriv_H_go (h : d.Sees w) :
    HasDerivAt (fun v => H n (d.go v)) (letters n (form p w 1) * H n (d.go w)) w := by
  let R : Words ℂ n ≃L[ℂ] (W n → ℂ) :=
    (Series.coeffEquivₗ ℂ).toContinuousLinearEquiv
  suffices k : HasDerivAt (fun v => R (H n (d.go v)))
      (R (letters n (form p w 1) * H n (d.go w))) w by
    simpa [Function.comp_def] using! R.symm.hasFDerivAt.comp_hasDerivAt w k
  apply hasDerivAt_pi.mpr
  rintro ⟨l,hl⟩
  simp_rw [show ∀ F, R F = F.coeff from fun _ => rfl, Series.coeff_eq]
  change HasDerivAt (fun v => H n (d.go v) l)
    ((letters n (form p w 1) * H n (d.go w)) l) w
  cases l with
  | nil =>
    simp only [Series.mul_apply_nil, letters_nil, zero_mul]
    simp_rw [show ∀ e : Dot p, H n e [] = 1 from fun e => (hol n e.path).prop]
    exact hasDerivAt_const ..
  | cons b l =>
    rw [letters_mul_cons _ _ _ _ hl]
    let f v := p.equiv (d.go v).pt
    have hf : HolAt f w :=
      regAt_subtype.mpr (holAt_iff.mpr (analyticAt_id.congr (z_go_near h).symm))
    have eval : (poleForm p.punct b).eval f w = form p w 1 b := by
      rw [poleForm_eval _ _ hf]
      change deriv (z ∘ d.go) w / ((d.go w).z - _) = _
      rw [z_go h, (z_go_near h).deriv_eq, deriv_id, div_eq_mul_inv, form,
        Ring.inverse_eq_inv]
      rfl
    rw [← eval]
    exact (holonomy_deriv_cons (b := .fin n) (poleForm p.punct) _ _ _ hl).branch hf
      ((branch _).comp (continuousAt_go_left h))

lemma go_z_near (d : Dot p) : ∀ᶠ e in 𝓝 d, d.go e.z = e := by
  obtain ⟨U,hU,hd,hi⟩ := lh.isLocallyInjective d
  filter_upwards [hU.eventually_mem hd, continuous_z.continuousAt.eventually d.eventually_sees,
    ((continuousAt_go_left d.sees_self).comp continuous_z.continuousAt).eventually
      (hU.eventually_mem (by simpa))] with e he hs hu
  exact hi hu he (z_go hs)

lemma deriv_H {f : ℂ → Dot p} (hf : ContinuousAt f s) {a}
    (ha : HasDerivAt (z ∘ f) a s) :
    HasDerivAt (fun v => H n (f v)) (letters n (form p (f s).z a) * H n (f s)) s := by
  have h := (deriv_H_go n (f s).sees_self).scomp s ha
  rw [go_self, ← smul_mul_assoc, ← letters_smul, ← form_smul, mul_one] at h
  exact h.congr_of_eventuallyEq ((hf.eventually (go_z_near _)).mono fun v hv => congrArg _ hv.symm)

lemma analytic_H {f : E → Dot p} (hf : ContinuousAt f x)
    (ha : AnalyticAt ℂ (z ∘ f) x) :
    AnalyticAt ℂ (fun v => H n (f v)) x := by
  have h : AnalyticAt ℂ (fun w => H n ((f x).go w)) (f x).z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((f x).eventually_sees.mono fun _ hw => (deriv_H_go n hw).differentiableAt)
  refine (h.comp (f := z ∘ f) (x := x) ha).congr ?_
  exact (hf.eventually (go_z_near (f x))).mono fun v hv => congrArg (H n) hv

def Hu (d : Dot p) : (Words ℂ n)ˣ :=
  MonoidHom.toHomUnits (Submonoid.subtype _) (hol n d.path)

def Hi (d : Dot p) : Words ℂ n := ((hol n d.path)⁻¹).val

lemma H_Hi (d : Dot p) : H n d * Hi n d = 1 :=
  (Hu n d).mul_inv

lemma inverse_H (d : Dot p) : Ring.inverse (H n d) = Hi n d :=
  Ring.inverse_unit (Hu n d)

lemma analytic_Hi {f : E → Dot p} (hf : ContinuousAt f x)
    (ha : AnalyticAt ℂ (z ∘ f) x) :
    AnalyticAt ℂ (fun v => Hi n (f v)) x := by
  simp_rw [← inverse_H]
  exact (analyticAt_inverse (Hu n (f x))).comp (x := x) (f := fun v => H n (f v)) (analytic_H n hf ha)

lemma deriv_Hi {f : ℂ → Dot p} (hf : ContinuousAt f s) {a}
    (ha : HasDerivAt (z ∘ f) a s) :
    HasDerivAt (fun v => Hi n (f v)) (-(Hi n (f s) * letters n (form p (f s).z a))) s := by
  have d := (hasFDerivAt_ringInverse (𝕜 := ℂ) (Hu n (f s))).comp_hasDerivAt s
    (f := fun v => H n (f v)) (deriv_H n hf ha)
  rw [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    show ((Hu n (f s))⁻¹).val = Hi n (f s) from rfl] at d
  simpa only [Function.comp_def, inverse_H, mul_assoc, H_Hi, mul_one] using d

end Dot

open Dot

lemma cmp1_expr (d e : Dot p) :
    (cmp1 n d e).val = Series.leftMatrix (H n e) * rightMatrix (Hi n d) * rootMat p n := rfl

lemma lin_comp {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : V →ₗ[ℂ] Y) {f : E → V} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun v => L (f v)) x :=
  (L.toContinuousLinearMap.analyticAt _).comp hf

lemma lin_der {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : V →ₗ[ℂ] Y) {f : ℂ → V} {a : V} (hf : HasDerivAt f a s) :
    HasDerivAt (fun v => L (f v)) (L a) s :=
  L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf

lemma analytic_cmp1 {f g : E → Dot p} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (ha : AnalyticAt ℂ (z ∘ f) x) (hb : AnalyticAt ℂ (z ∘ g) x) :
    AnalyticAt ℂ (fun v => (cmp1 n (f v) (g v)).val) x := by
  simp_rw [cmp1_expr]
  apply AnalyticAt.op_mul _ analyticAt_const
  apply AnalyticAt.op_mul
  · have e := lin_comp Series.leftMatrix.toLinearMap (analytic_H n hg hb)
    simp only [AlgHom.toLinearMap_apply] at e
    exact e
  · exact lin_comp rightMatrix (analytic_Hi n hf ha)

lemma Dot.analytic_log {f : E → Dot p} (hf : ContinuousAt f x)
    (ha : AnalyticAt ℂ (z ∘ f) x) :
    AnalyticAt ℂ (fun v => (f v).log) x := by
  simpa only [cmp1_short_empty, log_one, sub_zero] using
    (analytic_cmp1 1 (f := fun _ => 1) continuousAt_const hf analyticAt_const ha).op_apply
      (short le_rfl) emptyW

@[fun_prop] lemma Dot.continuous_log : Continuous (log (p := p)) := by
  refine continuous_iff_continuousAt.mpr fun d => ?_
  exact ((analytic_log (continuousAt_go_left d.sees_self)
    (analyticAt_id.congr (z_go_near d.sees_self).symm)).continuousAt.comp
      (x := d) continuous_z.continuousAt).congr
        ((go_z_near d).mono fun _ h => congrArg log h)

lemma deriv_cmp1 {f g : ℂ → Dot p} (hf : ContinuousAt f s) (hg : ContinuousAt g s) {a b}
    (ha : HasDerivAt (z ∘ f) a s) (hb : HasDerivAt (z ∘ g) b s) :
    HasDerivAt (fun v => (cmp1 n (f v) (g v)).val)
      (omega1 p n (f s).z (g s).z a b * (cmp1 n (f s) (g s)).val) s := by
  have d := ((lin_der Series.leftMatrix.toLinearMap (deriv_H n hg hb)).mul
    (lin_der rightMatrix (deriv_Hi n hf ha))).mul_const (rootMat p n)
  simp only [AlgHom.toLinearMap_apply, map_mul, map_neg, rightMatrix_mul,
    mul_neg, ← sub_eq_add_neg] at d
  simp_rw [cmp1_expr, omega1]
  rw [← mul_assoc, sub_mul, ← mul_assoc, ← mul_assoc, ← (leftMatrix_comm _ _).eq, mul_assoc
    (Series.leftMatrix (H n (g s)))]
  exact d

variable [Fintype ι]

namespace Site

variable (t : Site p ι)

lemma z_go_near : z ∘ t.go =ᶠ[𝓝 t.z] id :=
  t.eventually_sees.mono fun _ => z_go

lemma go_z_near : ∀ᶠ u in 𝓝 t, t.go u.z = u := by
  have h : ∀ᶠ u in 𝓝 t, ∀ i, t.go u.z i = u i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually ((t i).go_z_near)
  exact h.mono fun _ => funext

omit [Fintype ι] in
lemma continuousAt_go_self : ContinuousAt t.go t.z :=
  (continuousAt_go t.sees_self).comp (continuousAt_const.prodMk continuousAt_id)

lemma map_z : Filter.map z (𝓝 t) = 𝓝 t.z := by
  refine le_antisymm continuous_z.continuousAt ?_
  calc
    𝓝 t.z = Filter.map id (𝓝 t.z) := by simp
    _ = Filter.map (z ∘ t.go) (𝓝 t.z) := (map_congr t.z_go_near).symm
    _ ≤ _ := by
      rw [← Filter.map_map]
      apply Filter.map_mono
      simpa [Tendsto] using t.continuousAt_go_self.tendsto

omit [Fintype ι] in
@[fun_prop] lemma continuous_log : Continuous (log (p := p) (ι := ι)) :=
  by unfold log; fun_prop

end Site

variable [DecidableEq ι]

lemma analytic_cmp {f : E → Site p ι} (hf : ContinuousAt f x)
    (ha : AnalyticAt ℂ (Site.z ∘ f) x) :
    AnalyticAt ℂ (fun v => (cmp n (f v)).val) x := by
  have hz (i) : AnalyticAt ℂ (fun v => (f v i).z) x :=
    (analyticAt_pi_iff (f := fun i v => (f v i).z)).mp ha i
  apply analyticAt_op_iff.mpr
  intro w u
  simp only [cmp, tensorFamily_val, piKronecker_apply]
  refine Finset.analyticAt_fun_prod _ (f := fun i v =>
    (cmp1 n (f v (i,false)) (f v (i,true))).val (w i) (u i)) (fun i _ => ?_)
  exact (analytic_cmp1 n (continuousAt_pi.mp hf (i,false)) (continuousAt_pi.mp hf (i,true))
    (hz _) (hz _)).op_apply (w i) (u i)

lemma analytic_cmp_go (t : Site p ι) :
    AnalyticAt ℂ (fun w => (cmp n (t.go w)).val) t.z :=
  analytic_cmp n t.continuousAt_go_self (analyticAt_id.congr t.z_go_near.symm)

@[fun_prop] lemma continuous_cmp :
    Continuous (fun t : Site p ι => (cmp n t).val) := by
  refine continuous_iff_continuousAt.mpr fun t =>
    ((analytic_cmp_go n t).continuousAt.comp (x := t) Site.continuous_z.continuousAt).congr ?_
  exact t.go_z_near.mono fun _ h => congrArg (fun e => (cmp n e).val) h

open scoped Matrix.Norms.Elementwise in
lemma deriv_kron {μ : Type*} [Fintype μ] [DecidableEq μ]
    {A : ℂ → ι → Matrix μ μ ℂ} {M : ι → Matrix μ μ ℂ}
    (h : ∀ i, HasDerivAt (fun v => A v i) (M i * A s i) s) :
    HasDerivAt (fun v => piKronecker (A v))
      ((∑ i, TPower.slot i (M i)) * piKronecker (A s)) s := by
  rw [Finset.sum_mul]
  simp_rw [slot_kron]
  have hA : HasDerivAt A (fun i => M i * A s i) s := hasDerivAt_pi.mpr h
  have d := ((TPower.isPoly_piKronecker ℂ).differentiable (A s)).hasFDerivAt.comp_hasDerivAt s hA
  exact d.congr_deriv (TPower.fderiv_piKronecker ℂ (A s) (fun i => M i * A s i))

lemma deriv_cmp {f : ℂ → Site p ι} (hf : ContinuousAt f s) {a}
    (ha : HasDerivAt (Site.z ∘ f) a s) :
    HasDerivAt (fun v => (cmp n (f v)).val)
      (omega p n (f s).z a * (cmp n (f s)).val) s := by
  unfold omega cmp
  simp_rw [tensorFamily_val]
  refine deriv_kron (fun i => ?_)
  exact deriv_cmp1 n (continuousAt_pi.mp hf (i,false)) (continuousAt_pi.mp hf (i,true))
    (hasDerivAt_pi.mp ha _) (hasDerivAt_pi.mp ha _)

open PowerSeries Flags

lemma tay_omega (z a : ℂ → Coord ι → ℂ)
    (hz : AnalyticAt ℂ z 0) (ha : AnalyticAt ℂ a 0)
    (hs : ∀ s i, Safe p (z s i)) :
    AnalyticAt ℂ (fun s => omega p n (z s) (a s)) 0 ∧
    taylorMatrix (fun s => omega p n (z s) (a s)) =
      omega p n (fun i => taylorSeries 0 (fun s => z s i))
        (fun i => taylorSeries 0 (fun s => a s i)) := by
  let R := analyticAtSubalgebra 0
  let ev s : R →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) s).comp R.val.toRingHom
  let Z (i) : R := ⟨fun s => z s i, (analyticAt_pi_iff (f := fun i s => z s i)).mp hz i⟩
  let A (i) : R := ⟨fun s => a s i, (analyticAt_pi_iff (f := fun i s => a s i)).mp ha i⟩
  have clear (i) : Clear p (Z i) := by
    intro b
    let u : R := Z i - algebraMap ℚ R (p.emb b)
    have ne (s) : u.val s ≠ 0 := by
      change ev s (Z i - _) ≠ 0
      rw [map_sub, RingHom.map_rat_algebraMap]
      exact ((clear_iff p _).mpr (hs s i) b).ne_zero
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, (mem_analyticAtSubalgebra.mp u.property).inv (ne 0)⟩, ?_⟩
    exact Subtype.ext (funext fun s => mul_inv_cancel₀ (ne s))
  have eq (s) : omega p n (z s) (a s) = (omega p n Z A).map (ev s) :=
    (map_omega p n (ev s) Z A clear).symm
  simp_rw [eq]
  exact ⟨analyticAt_op_iff.mpr (fun i j => (omega p n Z A i j).property),
    map_omega p n (taylorSeriesHom 0).toRingHom Z A clear⟩

variable (t : Site p ι) (c : Coord ι → ℂ)

omit [DecidableEq ι] in
lemma analytic_z_ray :
    AnalyticAt ℂ (Site.z ∘ t.ray c) 0 :=
  (analyticAt_const.fun_add (analyticAt_id.smul analyticAt_const)).congr
    (show (fun s : ℂ => t.z + s • c) =ᶠ[𝓝 0] _ from (t.ray_near c).mono fun _ h => h.1.symm)

lemma analytic_cmp_ray : AnalyticAt ℂ (fun s => (cmp n (t.ray c s)).val) 0 :=
  analytic_cmp n (t.ray_near c).self_of_nhds.2 (analytic_z_ray t c)

lemma taylorMatrix_cmp :
    taylorMatrix (fun s => (cmp n (t.ray c s)).val) =
      (drive p n t.z c).val * (cmp n t).val.map C := by
  let f s := (cmp n (t.ray c s)).val
  have hf : AnalyticAt ℂ f 0 := analytic_cmp_ray ..
  let z := Site.z ∘ t.ray c
  have he : z =ᶠ[𝓝 0] fun s => t.z + s • c := (t.ray_near c).mono fun _ h => h.1
  have dz : ∀ᶠ s in 𝓝 0, HasDerivAt z c s := by
    filter_upwards [he.eventually_nhds] with s hs
    apply HasDerivAt.congr_of_eventuallyEq _ hs
    simpa using (((hasDerivAt_id' s).smul_const c).const_add t.z)
  have hd : deriv f =ᶠ[𝓝 0] fun s => omega p n (z s) c * f s := by
    filter_upwards [dz,t.ray_near c] with s e g
    exact (deriv_cmp n g.2 e).deriv
  have hc : (taylorMatrix f).map constantCoeff = (cmp n t).val := calc
    _ = f 0 := Matrix.ext fun _ _ => constantCoeff_taylorSeries ..
    _ = _ := by simp [f]
  rw [← hc]
  apply drive_factor p n t.z c (taylorMatrix f)
  obtain ⟨ao,eo⟩ := tay_omega n z (fun _ => c) (analytic_z_ray ..) analyticAt_const
    (p := p) (fun _ => Site.safe _)
  have tz (i) : taylorSeries 0 (fun s => z s i) = lines t.z c i := calc
    _ = taylorSeries 0 (fun s => t.z i + c i * s) := by
      apply taylorSeries_congr
      exact he.mono fun s hs => (congrFun hs i).trans (congrArg (t.z i + ·) (mul_comm s (c i)))
    _ = _ := by
      rw [taylorSeries_fun_add analyticAt_const (g := fun s => c i * s) (analyticAt_const.mul analyticAt_id),
        taylorSeries_const_mul _ _ (fun s => s)]
      simp [lines,line]
  rw [← taylorMatrix_deriv hf, taylorMatrix_congr hd, taylorMatrix_mul ao hf, eo]
  simp only [tz, taylorSeries_const]
  rfl

/-! ## Normalized transport -/

lemma analytic_unit_inv {μ : Type*} [Fintype μ] [DecidableEq μ] {f : E → GL μ ℂ}
    (hf : AnalyticAt ℂ (fun v => (f v).val) x) :
    AnalyticAt ℂ (fun v => ((f v)⁻¹).val) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact hf.op_inv (f x).isUnit

/-- Transport from one site to another. -/
def ride (u : Site p ι) : GL (Ix n ι) ℂ := cmp n u * (cmp n t)⁻¹

@[simp] lemma ride_self : ride n t t = 1 := mul_inv_cancel _

lemma inv_ride (u) : (ride n t u)⁻¹ = ride n u t := by rw [ride, _root_.mul_inv_rev, inv_inv, ride]

lemma ride_mul (u v) : ride n u v * ride n t u = ride n t v := by
  simp [ride, mul_assoc]

lemma analytic_ride {f : E → Site p ι} (hf : ContinuousAt f x)
    (ha : AnalyticAt ℂ (Site.z ∘ f) x) :
    AnalyticAt ℂ (fun v => (ride n t (f v)).val) x :=
  (analytic_cmp n hf ha).op_mul analyticAt_const

lemma analytic_ride_ray :
    AnalyticAt ℂ (fun s => (ride n t (t.ray c s)).val) 0 :=
  (analytic_cmp_ray n t c).op_mul analyticAt_const

lemma taylorMatrix_ride :
    taylorMatrix (fun s => (ride n t (t.ray c s)).val) =
      (drive p n t.z c).val := by
  simp only [ride, Units.val_mul]
  rw [taylorMatrix_mul (analytic_cmp_ray ..) analyticAt_const, taylorMatrix_cmp, taylorMatrix_const,
    mul_assoc, ← Matrix.map_mul, Units.mul_inv]
  simp

lemma taylorMatrix_ride_inv :
    taylorMatrix (fun s => ((ride n t (t.ray c s))⁻¹).val) =
      ((drive p n t.z c)⁻¹).val := by
  symm
  apply Units.inv_eq_of_mul_eq_one_right
  rw [← taylorMatrix_ride, ← taylorMatrix_mul (analytic_ride_ray ..) (analytic_unit_inv (analytic_ride_ray ..))]
  simp only [Units.mul_inv, taylorMatrix_one]

lemma ride_switch (u) :
    ride n t u =
      tensorFamily (fun i => switch (hol n ((t (i,false)).link (u (i,false))),
        hol n ((t (i,true)).link (u (i,true))))) := by
  rw [ride, mul_inv_eq_iff_eq_mul, cmp, cmp, ← tensorFamily_mul]
  exact congrArg tensorFamily (funext fun _ => cmp1_move ..)

lemma gradedScaling_ride (u) : GradedScaling deg 1 (ride n t u).val := by
  rw [ride_switch]
  exact GradedScaling.kron (fun _ => gradedScaling_switch _)

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
