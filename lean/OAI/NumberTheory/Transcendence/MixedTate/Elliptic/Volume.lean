module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Total
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Volume and coordinate evaluation of forms

Evaluation of smooth forms on the Kuga cover in the global coordinate chart.
In particular the holomorphic volume form is nondegenerate at every point.
Also basic differential calculus for holomorphic functions on the upper half
plane and its product with ℂ, used to express volume forms.
-/

@[expose] public section
noncomputable section

open Filter Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KCover

open Analytic Form

variable {n : ℕ}

/-! ## Kuga coordinates -/

/-- Ambient vector space for coordinates. -/
abbrev Ambient (n : ℕ) := ℂ × (Fin n → ℂ)

def ambient (w : KCover n) : Ambient n := (w.1, w.2)

def plot (u : Ambient n) : KCover n := (ofComplex u.1, u.2)

@[simp] lemma plot_ambient (w : KCover n) : plot (ambient w) = w := by
  simp [plot, ambient]

lemma ambient_plot (w : KCover n) : ambient ∘ plot =ᶠ[𝓝 (ambient w)] id := by
  have hz := eventuallyEq_coe_comp_ofComplex w.1.im_pos
  filter_upwards [continuous_fst.continuousAt (x := ambient w) |>.tendsto.eventually hz]
    with u hu
  exact Prod.ext hu rfl

lemma chart_plot (w : KCover n) : ChartAt plot (ambient w) :=
  (chart_ofComplex w.1.im_pos).prod .id

lemma chart_ambient (w : KCover n) : ChartAt ambient w :=
  (chart_upper_coe w.1).prod .id

lemma tests_plot (w : KCover n) : Tests ⊤ plot (ambient w) :=
  .top (chart_plot w).regAt

/-- Evaluate on the global chart. -/
def inCoords (w : KCover n) : Form (KCover n) →ₐ[ℂ] Ext (Ambient n) :=
  evalHom (tests_plot w)

lemma inCoords_apply (w) (α : Form (KCover n)) :
    inCoords w α = α.eval plot (ambient w) :=
  evalHom_apply ..

lemma continuous_inCoords (α : Form (KCover n)) :
    Continuous (fun w => inCoords w α) := by
  simp only [inCoords_apply]
  exact continuous_iff_continuousAt.mpr (fun w =>
    (α.contDiffAt_eval (tests_plot w)).continuousAt.comp (chart_ambient w).continuousAt)

lemma inCoords_ext {α β : Form (KCover n)} (h : ∀ w, inCoords w α = inCoords w β) :
    α = β := by
  apply Form.ext
  intro m q s hq
  have hp : SmoothAt (ambient ∘ q) s := (chart_ambient _).regAt.comp hq.smoothAt
  have he : plot ∘ ambient ∘ q =ᶠ[𝓝 s] q := .of_forall (fun _ => plot_ambient _)
  have hq' : Tests ⊤ plot ((ambient ∘ q) s) := tests_plot _
  rw [α.eval_of_comp hq' hp he, β.eval_of_comp hq' hp he,
      Function.comp_apply, ← inCoords_apply, ← inCoords_apply, h]

lemma inCoords_value {α : Form (KCover n)} (ha : α.HasDeg 0) (w) :
    inCoords w α = algebraMap ℂ _ (α.value w) := by
  rw [inCoords_apply, ha.eval_deg_zero (tests_plot w).smoothAt, plot_ambient]

lemma inCoords_base_mul {a : Form ℍ} (ha : a.HasDeg 0) (w) (β : Form (KCover n)) :
    inCoords w (base n a * β) = a.value w.1 • inCoords w β := by
  rw [map_mul, inCoords_value (baseDeg ha), value_base, Algebra.smul_def]

def zCov (n : ℕ) : Cov (Ambient n) :=
  ContinuousLinearMap.fst ..

def tCov (i : Fin n) : Cov (Ambient n) :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ..)

lemma inCoords_dz (w : KCover n) : inCoords w (base n dz) = Ext.ι (zCov n) := by
  have he : (base n zForm).value ∘ plot =ᶠ[𝓝 (ambient w)] zCov n := by
    filter_upwards [ambient_plot w] with u h
    rw [Function.comp_apply, value_base, value_zForm]
    exact congrArg Prod.fst h
  rw [inCoords_apply, dz, ← d_base, (baseDeg zDeg).eval_d_deg_zero (tests_plot w),
    he.fderiv_eq, (zCov n).fderiv]

lemma inCoords_dt (w : KCover n) (i : Fin n) :
    inCoords w (dt i) = Ext.ι (tCov i) := by
  have he : (tForm i).value ∘ plot = tCov i := funext fun _ => value_tForm ..
  rw [inCoords_apply, dt, (tDeg i).eval_d_deg_zero (tests_plot w), he, (tCov i).fderiv]

def coordCov (n : ℕ) : Fin (n+1) → Cov (Ambient n) :=
  Fin.cons (zCov n) tCov

def coordVec (n : ℕ) : Fin (n+1) → Ambient n :=
  Fin.cons (1,0) (fun i => (0, Pi.single i 1))

lemma coordCov_dual (i j : Fin (n+1)) :
    coordCov n i (coordVec n j) = if i = j then 1 else 0 := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [coordCov, coordVec, zCov, tCov, Pi.single_apply]
  exact (Fin.succ_ne_zero _).symm

lemma inCoords_vol (w : KCover n) : inCoords w (vol n) = Ext.wedge (n+1) (coordCov n) := by
  rw [vol, map_mul, map_tupleProd, inCoords_dz, Ext.wedge_succ, Ext.wedge_def]
  simp only [coordCov, Fin.cons_zero, Fin.cons_succ, tupleProd, inCoords_dt]

lemma eval_inCoords_vol (w : KCover n) :
    Ext.eval (coordVec n) (inCoords w (vol n)) = 1 := by
  rw [inCoords_vol, Ext.eval_wedge, show Matrix.of
      (fun i j => coordCov n i (coordVec n j)) = 1 from
    Matrix.ext (fun i j => (coordCov_dual i j).trans (Matrix.one_apply ..).symm),
    Matrix.det_one]

lemma eval_inCoords_base_mul_vol {a : Form ℍ} (ha : a.HasDeg 0) (w) :
    Ext.eval (coordVec n) (inCoords w (base n a * vol n)) = a.value w.1 := by
  rw [inCoords_base_mul ha, map_smul, eval_inCoords_vol, smul_eq_mul, mul_one]

/-! ## Calculus -/

/-- Complex-differentiable function on the upper half plane. -/
lemma d_upper {a b : Form ℍ} (ha : a.HasDeg 0) (hb : b.HasDeg 0)
    (h : ∀ z : ℍ, HasDerivAt (a.value ∘ ofComplex) (b.value z) z) :
    d a = b * dz := by
  apply Form.ext
  intro m q s hq
  have hd : HasFDerivAt (a.value ∘ q)
      (b.value (q s) • fderiv ℝ (zForm.value ∘ q) s) s := by
    have hz : HasDerivAt (a.value ∘ ofComplex) (b.value (q s)) ((zForm.value ∘ q) s) := by
      rw [Function.comp_apply, value_zForm]; exact h _
    have ht : SmoothAt (zForm.value ∘ q) s :=
      (zForm.smoothOn_value (by trivial)).comp hq.smoothAt
    simpa [Function.comp_def] using hz.comp_hasFDerivAt s ht.differentiableAt.hasFDerivAt
  rw [ha.eval_d_deg_zero hq, eval_mul, hb.eval_deg_zero hq.smoothAt, dz,
    zDeg.eval_d_deg_zero hq, hd.fderiv, map_smul, Algebra.smul_def]

lemma fderiv_base {f : ℍ → ℂ} (w : KCover n) {c : ℂ}
    (h : HasDerivAt (f ∘ ofComplex) c w.1) :
    fderiv ℝ (fun u => f (plot u).1) (ambient w) = c • zCov n := by
  have h' : HasDerivAt (f ∘ ofComplex) c (zCov n (ambient w)) := h
  exact (h'.comp_hasFDerivAt _ (zCov n).hasFDerivAt).fderiv

lemma fderiv_fiber {f : ℍ × ℂ → ℂ} (w : KCover n) (i : Fin n) {c : ℂ}
    (hf : HolAt f (w.1, w.2 i)) (h : HasDerivAt (fun v => f (w.1, v)) c (w.2 i)) :
    ∃ b : ℂ,
      fderiv ℝ (fun u => f ((plot u).1, (plot u).2 i)) (ambient w) =
      b • zCov n + c • tCov i := by
  let F (p : ℂ × ℂ) := f (ofComplex p.1, p.2)
  let t := w.2 i
  let p : ℂ × ℂ := (w.1, t)
  have hg : HolAt F p := by
    have h₁ : HolAt (fun q : ℂ × ℂ => (ofComplex q.1, q.2)) p :=
      ((regAt_ofComplex (z := p.1) w.1.im_pos).comp regAt_fst).prodMk regAt_snd
    exact RegAt.comp (g := f) (by simpa [p] using hf) h₁
  let L := fderiv ℂ F p
  have hF : HasFDerivAt F L p := hg.analyticAt.differentiableAt.hasFDerivAt
  have e : L (0, 1) = c := by
    apply (hF.comp_hasDerivAt (f := fun v => (p.1, v)) t
      (HasDerivAt.prodMk (hasDerivAt_const t p.1) (hasDerivAt_id _))).unique
    simpa [Function.comp_def, F, p] using h
  let pr := (zCov n).prod (tCov i)
  refine ⟨L (1,0), ((hF.restrictScalars ℝ).comp (f := pr) (ambient w)
    pr.hasFDerivAt).fderiv.trans ?_⟩

  apply ContinuousLinearMap.ext
  intro u
  change L (u.1, u.2 i) = L (1,0) * u.1 + c * u.2 i
  rw [show ((u.1, u.2 i) : ℂ × ℂ) = u.1 • (1,0) + u.2 i • (0,1) by ext <;> simp,
    map_add, map_smul, map_smul, e, smul_eq_mul, smul_eq_mul]
  ring

/-! ## Scaling -/

variable (a : Fin n → ℝ)

def rescale (w : KCover n) : KCover n :=
  (w.1, fun i => a i * w.2 i)

@[fun_prop] lemma regAt_rescale {k : Reg} (w : KCover n) : RegAt k (rescale a) w :=
  regAt_fst.prodMk (regAt_pi.mpr (fun i => regAt_const.mul (regAt_snd.apply i)))

abbrev rescalePull : Form (KCover n) →ₐ[ℂ] Form (KCover n) :=
  pullGlobal (rescale a) (regAt_rescale a)

lemma X_rescale (i) (j) (w) : X i j (rescale a w) = a i * X i j w := by
  refine flat_unique w.1 (a i * w.2 i) (fun j => a i * X i j w) ?_ j
  push_cast
  rw [mul_left_comm, ← mul_add, X_eq]

set_option backward.isDefEq.respectTransparency false in
lemma rescalePull_XForm (i) (j) :
    rescalePull a (XForm i j) = (a i : ℂ) • XForm i j := by
  refine ((XDeg ..).pull _ _).ext ((XDeg ..).smul _) ?_
  intro w hw
  rw [value_smul]
  simp [value_pull _ hw, X_rescale]

set_option backward.isDefEq.respectTransparency false in
lemma rescalePull_dX (i) (j) :
    rescalePull a (dX i j) = (a i : ℂ) • dX i j := by
  simpa [rescalePull, pullGlobal, d_pull, dX] using congrArg d (rescalePull_XForm a i j)

set_option backward.isDefEq.respectTransparency false in
lemma rescalePull_base (b : Form ℍ) : rescalePull a (base n b) = base n b := by
  simp only [rescalePull, base, pullGlobal, ← pull_comp]
  rfl

lemma rescalePull_total (b : (Fin n → Fin 2) → Form ℍ) :
    rescalePull a (total b) = (∏ i, (a i : ℂ)) • total b := by
  simp only [total_apply, map_sum, map_mul, rescalePull_base, map_tupleProd, rescalePull_dX,
    tupleProd_smul, mul_smul_comm, Finset.smul_sum]

lemma rescalePull_vol : rescalePull a (vol n) = (∏ i, (a i : ℂ)) • vol n := by
  rw [vol_total, rescalePull_total]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KCover
