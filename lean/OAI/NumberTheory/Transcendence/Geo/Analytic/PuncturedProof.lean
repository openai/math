module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.Punctured
import OAI.NumberTheory.Transcendence.Geo.Analytic.PuncturedBasis
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth cohomology on a punctured polydisc

Use restriction to the product of small circles, a smooth homotopy equivalence. This
reduces to checking that the indicated dlog-forms give a basis of invariant forms there.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Punctured

open Function Set Form Filter
open TopologicalSpace (Opens)

namespace Calc

/-! ## The unit circle -/

local instance : Plots Circle := Plots.induced (↑· : Circle → ℂ)

variable {X : Type} [TopologicalSpace X] [Plots X]
  {Y : Type} [TopologicalSpace Y] [Plots Y]

lemma circle_iff {g : X → Circle} {x : X} :
    SmoothAt g x ↔ SmoothAt (fun y => (g y : ℂ)) x :=
  regAt_subtype

local instance : RegMul .smooth Circle where
  regAt_mul := circle_iff.mpr ((circle_iff.mp regAt_fst).mul (circle_iff.mp regAt_snd))

lemma circle_exp {x} : SmoothAt Circle.exp x :=
  circle_iff.mpr (smoothAt_of_contDiff (f:=fun t : ℝ => Complex.exp (t * Complex.I)) ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))

lemma circle_section (z : Circle) :
    ∃ g : Circle → ℝ, SmoothAt g z ∧ ∀ w, Circle.exp (g w) = w := by
  refine ⟨fun w => (Complex.log (w * z⁻¹ : Circle)).im + Complex.arg z, ?_, ?_⟩
  · have h : SmoothAt (fun w : Circle => ((w * z⁻¹ : Circle) : ℂ)) z :=
      circle_iff.mp (regAt_id.mul regAt_const)
    have h' : ((z * z⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane := by
      rw [mul_inv_cancel,Circle.coe_one]; exact Complex.one_mem_slitPlane
    exact ((holAt_of_analyticAt (analyticAt_clog h')).smoothAt.comp
      (f:=fun w : Circle => ((w * z⁻¹ : Circle) : ℂ)) h).im.add regAt_const
  · intro w
    rw [Circle.exp_add, Complex.log_im, Circle.exp_arg, Circle.exp_arg, inv_mul_cancel_right]

/-- Radial projection. -/
def dir (z : ℂ) := Circle.exp z.arg

lemma dir_mul (z : ℂ) : ‖z‖ * (dir z : ℂ) = z :=
  Complex.norm_mul_exp_arg_mul_I z

lemma smooth_dir {z : ℂ} (hz : z ≠ 0) : SmoothAt dir z := by
  have hn : SmoothAt (‖·‖) z :=
    smoothAt_iff.mpr ((eventually_ne_nhds hz).mono fun _ hw => contDiffAt_norm ℝ hw)
  refine circle_iff.mpr ((regAt_id.div hn.ofReal (by simpa)).congr ?_)
  filter_upwards [eventually_ne_nhds hz] with w hw
  rw [div_eq_iff (by simpa),mul_comm,dir_mul]


lemma dir_mul_pos {r : ℝ} (hr : 0 < r) (z : Circle) :
    dir (r * (z : ℂ)) = z := by
  apply Circle.ext
  have h := dir_mul (r * (z : ℂ))
  rw [norm_mul,Circle.norm_coe,mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
  exact mul_left_cancel₀ (by exact_mod_cast hr.ne') h

/-! ## The torus as homogeneous space -/

section
variable {J : Type} [Fintype J]

def rotations : Velocity (J → ℝ) (J → Circle) where
  act u z i := Circle.exp (u i) * z i
  smoothAt := RegAt.pi fun i => (circle_exp.comp (regAt_fst.apply i)).mul (regAt_snd.apply i)
  act_zero z := funext fun i => by simp
  act_add u v z := funext fun i => by simp [mul_assoc]

lemma orbit_one (u : J → ℝ) (i : J) :
    rotations.orbit 1 u i = Circle.exp (u i) := mul_one _

lemma homogeneous : (rotations (J:=J)).Homogeneous 1 := by
  intro z
  choose g hg he using fun i => circle_section (z i)
  exact ⟨fun w i => g i (w i), RegAt.pi fun i => (hg i).comp (f:=fun w : J → Circle => w i) (regAt_apply i),
    .of_forall fun w => funext fun i => (orbit_one _ _).trans (he i _)⟩

lemma full : (rotations (J:=J)).Full := by
  classical
  unfold Velocity.Full
  refine top_unique ((Pi.basisFun ℝ J).span_eq ▸ ?_)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (Submodule.smul_mem_iff _ Real.two_pi_pos.ne').mp
  apply Submodule.subset_span
  intro z
  funext j
  by_cases h : j = i <;> simp [h,rotations]

def cotangent : Module.Basis J ℂ (Cov (J → ℝ)) :=
  (Cov.dual (Pi.basisFun ℝ J)).map
    (LinearEquiv.smulOfNeZero ℂ _ Complex.I Complex.I_ne_zero)

lemma cotangent_apply (i : J) (u : J → ℝ) : cotangent i u = u i * Complex.I := by
  rw [cotangent,Module.Basis.map_apply]
  change Complex.I * (Cov.dual _ i u) = _
  rw [Cov.dual_apply, Pi.basisFun_repr, mul_comm]

lemma cotangent_bar (i : J) : Cov.bar (cotangent i) = - cotangent i := by
  ext u : 1
  simp [cotangent_apply]

lemma orbit_calc (i : J) (r : ℂ) {α : Form (J → Circle)}
    (h : IsDlog α (fun z => r * (z i : ℂ))) (u) :
    α.eval (rotations.orbit 1) u = Ext.ι (cotangent i) := by
  obtain ⟨hz,hn,rfl⟩ := h
  let z := fun w : J → Circle => r * (w i : ℂ)
  have e : z ∘ rotations.orbit 1 = fun v => r * Complex.exp (cotangent i v) :=
    funext fun v => by simp [z,orbit_one,cotangent_apply]
  have hd : HasFDerivAt (z ∘ rotations.orbit 1) (z (rotations.orbit 1 u) • cotangent i) u := by
    rw [← comp_apply (f:=z),e]
    beta_reduce
    rw [mul_smul]
    exact (cotangent i).hasFDerivAt.cexp.const_mul r
  rw [eval_dlog _ _ (rotations.testOrbit _ _),hd.fderiv,map_smul,inv_smul_smul₀ (hn _ trivial)]

end

variable {I : Type} [Fintype I] [LinearOrder I] {S : Finset I}

lemma torusBasis (r : ℂ) {t : I → Form (S → Circle)}
    (h : ∀ i : S, IsDlog (t i) (fun z => r * (z i : ℂ))) (m) :
    Basis S t m := by
  refine Basis.of_invariant cotangent full homogeneous
    (fun i => homogeneous.invariant_of_orbit_const (orbit_calc i r (h i)))
    (fun i => (h i).hasDeg) ?_ ?_
  · intro i
    refine homogeneous.ext_orbit fun u => ?_
    rw [eval_bar,eval_neg,orbit_calc i r (h i),Ext.bar_ι,cotangent_bar,map_neg]
  · intro i
    rw [Velocity.symbol_apply,orbit_calc i r (h i)]


/-! ## Retraction -/

lemma pull_bijective {U : Opens X} {W : Opens Y}
    {g : Y → X} (hg : SmoothOn g W) (mg : MapsTo g W U)
    {b : X → Y} (hb : SmoothOn b U) (mb : MapsTo b U W)
    (hbg : EqOn (b ∘ g) id W)
    {F} (h : Cylinder U U 0 1 F)
    (h₀ : EqOn (fun x => F (0,x)) id U)
    (h₁ : EqOn (fun x => F (1,x)) (g ∘ b) U)
    (m : ℤ) : Bijective ((pullCx g hg mg).H m) := by
  refine ⟨LeftInverse.injective (g := (pullCx b hb mb).H m) ?_, ?_⟩
  · intro c
    obtain ⟨α,_,hd,rfl⟩ := cls_surj c
    rw [← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,← pullCx_comp,pullCx_cls _ _ _ _ hd]
    rw [← sub_eq_zero, ← cls_sub]
    case h => rw [d_pull,hd,map_zero]
    case h' => exact hd
    have k := h.K_d α
    rw [hd,map_zero,zero_add] at k
    convert cls_d m (h.K α) using 2
    rw [k]
    exact congrArg₂ (· - ·) (pull_congr h₁ _).symm ((pull_congr h₀ α).trans (pull_id α)).symm
  · intro c
    exact ⟨(pullCx b hb mb).H m c, by
      have e : pullCx (b ∘ g) (hb.comp hg mg) (mb.comp mg) = .id _ :=
        (pullCx_congr hbg).trans pullCx_id
      rw [← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,← pullCx_comp,e]; simp⟩


lemma segment_ne {t c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ≠ 0) (hc : c > 0) :
    (1-t) • z + t • (c * (dir z : ℂ)) ≠ 0 := by
  have h : (1-t)*‖z‖ + t*c ∈ Ioi (0 : ℝ) :=
    (convex_Ioi (0:ℝ)) (mem_Ioi.mpr (norm_pos_iff.mpr hz)) hc
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have := mul_ne_zero (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp h).ne') (dir z).coe_ne_zero
  simpa only [Complex.ofReal_add,Complex.ofReal_mul,add_mul,mul_assoc,dir_mul,
    Complex.real_smul] using this

variable {ι : Type} [Fintype ι] {a : ι → ℂ} {r : ℝ} {f : S → ι}

omit [LinearOrder I] in
lemma exists_torus (U : Opens X) (e : Chart X (ι → ℂ))
    (hf : Injective f) (ha : ∀ i, a (f i) = 0) (hr : 0 < r)
    (hs : e.source = U) (ht : e.target = region f a r) :
    ∃ (g : (S → Circle) → X) (hg : SmoothOn g univ) (mg : MapsTo g univ U) (c : ℂ),
      (∀ m, Bijective ((pullCx (U:=⊤) g hg mg).H m)) ∧
      (∀ z i, e (g z) (f i) = c * (z i : ℂ)) := by
  obtain ⟨c,hc,lt⟩ := exists_between hr
  let g' (z : S → Circle) : ι → ℂ :=
    extend f (fun i => c * (z i : ℂ)) a
  have atf (z) (i) : g' z (f i) = c * (z i : ℂ) := hf.extend_apply ..
  have off (z) {j} (hj : j ∉ range f) : g' z j = a j := extend_apply' _ _ _ hj
  have smooth_g' (z) : SmoothAt g' z := by
    refine regAt_pi.mpr fun j => ?_
    by_cases h : j ∈ range f
    · obtain ⟨i,rfl⟩ := h
      simp only [atf]
      exact regAt_const.mul (circle_iff.mp (regAt_apply i))
    · simp only [off _ h]
      exact regAt_const
  have into (z) : g' z ∈ region f a r := by
    constructor
    · refine Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr fun j => ?_)
      by_cases h : j ∈ range f
      · obtain ⟨i,rfl⟩ := h
        rwa [atf,ha,dist_zero_right,norm_mul,Circle.norm_coe,mul_one,
             Complex.norm_of_nonneg hc.le]
      · rwa [off _ h,dist_self]
    · intro i
      rw [atf]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (z i).coe_ne_zero

  have target (z) : g' z ∈ e.target := ht.symm ▸ into z
  have hg : SmoothOn (e.symm ∘ g') univ :=
    fun z _ => (e.symm.smoothAt (target z)).comp (smooth_g' z)
  have mg : MapsTo (e.symm ∘ g') univ U :=
    fun z _ => hs ▸ e.map_target (target z)
  have coord (z) (i) : e (e.symm (g' z)) (f i) = c * (z i : ℂ) := by
    rw [e.right_inv (target z),atf]
  refine ⟨_,hg,mg,c,?_,coord⟩
  have src {x} (hx : x ∈ U) : x ∈ e.source := hs.symm ▸ hx
  have reg {x} (hx : x ∈ U) : e x ∈ region f a r := ht ▸ e.map_source (src hx)
  let b (x) (i : S) := dir (e x (f i))
  have hb : SmoothOn b U := fun x hx => RegAt.pi fun i =>
    (smooth_dir ((reg hx).2 i)).comp (f:=fun y => e y (f i)) ((e.smoothAt (src hx)).apply (f i))
  have hbg : EqOn (b ∘ (e.symm ∘ g')) id univ := by
    intro z _
    funext i
    apply (congrArg dir (coord z i)).trans
    exact dir_mul_pos hc (z i)
  let seg (p : ℝ × X) := (1-p.1) • e p.2 + p.1 • g' (b p.2)
  have hom : Cylinder U U 0 1 (e.symm ∘ seg) := by
    intro t h x hx
    rw [uIcc_of_le zero_le_one] at h

    have mem : seg (t,x) ∈ e.target := by
      rw [ht]
      refine ⟨convex_ball _ _ (reg hx).1 (into (b x)).1
        (sub_nonneg.mpr h.2) h.1 (sub_add_cancel _ _), fun i => ?_⟩
      simp only [seg,Pi.add_apply, Pi.smul_apply,atf]
      exact segment_ne h ((reg hx).2 i) hc
    refine ⟨(e.symm.smoothAt mem).comp ?_,show _ ∈ (U : Set X) from hs ▸ e.map_target mem⟩
    have hb' : SmoothAt (fun p => g' (b p.2)) (t,x) :=
      ((smooth_g' _).comp (hb hx)).comp (f:=Prod.snd) (x:=(t,x)) regAt_snd
    have he' : SmoothAt (fun p => e p.2) (t,x) :=
      (e.smoothAt (src hx)).comp (f:=Prod.snd) (x:=(t,x)) regAt_snd
    exact ((regAt_const.sub regAt_fst).smul he').add (regAt_fst.smul hb')
  refine pull_bijective hg mg hb (fun _ _ => trivial) hbg hom ?_ ?_
  · intro x hx; simp [seg,e.left_inv (src hx)]
  · intro x _; simp [seg]

lemma done : Calculation := by
  intro I _ _ S X _ _ U t ι _ f a r e hf ha hr hs ht hd m
  obtain ⟨g,hg,mg,c,he,eqn⟩ := exists_torus U e hf ha hr hs ht
  refine Basis.of_pull (fun i => (hd i).closed) hg mg (he m) (torusBasis c ?_ m)
  intro i
  obtain ⟨hz,hn,hi⟩ := hd i
  rw [hi,pull_dlog]
  exact IsDlog.congr ⟨_,_,rfl⟩ (fun z _ => eqn z i)

end Calc

public theorem Calculation.assemblyStep : Calculation := Calc.done

end OAI.NumberTheory.Transcendence.Analytic.Punctured
