module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ComplexKernel

/-!
# The flat volume

We give invariance, and injectivity of multiplying base forms by this
volume. For injectivity, we evaluate on product plots in flat coordinates,
reducing to an exterior algebra calculation.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Kernel

open Analytic Form Elliptic KCover

variable {m : ℕ}

/-- Flat volume in one slot. -/
def ν (i : Fin m) := dX i 0 * dX i 1

/-- Product flat volume form. -/
def area (m : ℕ) : Form (KCover m) :=
  tupleProd ν

theorem νDeg (i : Fin m) : (ν i).HasDeg 2 :=
  (XDeg ..).d.mul (XDeg ..).d

theorem areaDeg (m : ℕ) : (area m).HasDeg (m * 2) :=
  hasDeg_tupleProd νDeg

theorem d_ν (i : Fin m) : d (ν i) = 0 := by
  simp [ν, dX, d_mul]

theorem d_area (m : ℕ) : d (area m) = 0 :=
  d_tupleProd_closed d_ν

theorem bar_area (m : ℕ) : bar (area m) = area m := by
  simp only [area, map_tupleProd, ν, map_mul, bar_dX]
  rfl

namespace Transform

variable {γ : SL(2, ℤ)} (g : Transform m γ)

private theorem det_mul {a b c d : ℂ} (h : a*d-b*c=1)
    {x y : Form (KCover m)} (hx : x.HasDeg 1) (hy : y.HasDeg 1) :
    (a • x + c • y) * (b • x + d • y) = x * y := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, hx.mul_self_odd (by decide),
    hy.mul_self_odd (by decide), hy.comm hx]
  simp [mul_comm c b]
  rw [add_comm, ← sub_eq_add_neg, ← sub_smul, h, one_smul]

theorem pull_ν (i : Fin m) : g.pull (ν i) = ν i := by
  have hdet : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    exact_mod_cast (Matrix.det_fin_two γ.val).symm.trans γ.property
  have e (j : Fin 2) : g.pull ((γ 0 j : ℂ) • dX i 0 + (γ 1 j : ℂ) • dX i 1) = dX i j := by
    rw [map_add, map_smul, map_smul, pull, ← pull_dX γ _ g.z g.c g.t i j, Fin.sum_univ_two]
  exact (congrArg g.pull (det_mul hdet (XDeg i 0).d (XDeg i 1).d)).symm.trans
    (by rw [map_mul, e, e]; rfl)

theorem pull_area : g.pull (area m) = area m := by
  simp only [area, map_tupleProd, pull_ν]

end Transform

section Contract

open Ext

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem wedge_drop {v : X} {ℓ : Cov X} {b : Ext X}
    (dual : ℓ v = 1) (hb : contract v b = 0) (h : b * ι ℓ = 0) : b = 0 := by
  simpa [contract_mul, hb, dual] using congrArg (fun x => Ext.sign (contract v x)) h

private theorem detect (ℓ : Fin m → Fin 2 → Cov X) (v : Fin m → Fin 2 → X)
    (dual : ∀ i j r s, ℓ i j (v r s) = if i = r ∧ j = s then 1 else 0)
    (b : Ext X) (hb : ∀ i j, contract (v i j) b = 0)
    (h : b * tupleProd (fun i => ι (ℓ i 0) * ι (ℓ i 1)) = 0) :
    b = 0 := by
  induction m generalizing b with
  | zero => simpa using h
  | succ m ih =>
    rw [tupleProd_succ, ← mul_assoc] at h
    have h' := ih _ (fun i => v i.succ) (by simp [dual]) _
      (fun i j => by simp [contract_mul, hb, dual, Ne.symm (Fin.succ_ne_zero i)]) h
    rw [← mul_assoc] at h'
    exact wedge_drop (ℓ := ℓ 0 0) (by simp [dual]) (hb 0 0)
      (wedge_drop (v := v 0 1) (by simp [dual]) (by simp [contract_mul, hb, dual]) h')

private abbrev Vert (m : ℕ) := Fin m → Fin 2 → ℝ

private abbrev cov (i : Fin m) (j : Fin 2) : Cov (X × Vert m) :=
  Complex.ofRealCLM.comp ((ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ X (Vert m))))

private theorem detect_fst (b : Ext X)
    (h : Ext.pull (ContinuousLinearMap.fst ℝ X (Vert m)) b *
      tupleProd (fun i => ι (cov i 0) * ι (cov i 1)) = 0) : b = 0 := by
  have hh := detect _ (fun i j => (0, Pi.single i (Pi.single j 1))) (by
    intro i j r s
    by_cases e : i = r <;> simp [cov, e, Pi.single_apply, apply_ite Complex.ofReal]) _ (by simp [contract_pull]) h
  have e := congrArg (Ext.pull (ContinuousLinearMap.inl ..)) hh
  rw [← AlgHom.comp_apply, ← Ext.pull_comp, map_zero] at e
  simpa using e

end Contract

/-- Parametrization in flat coordinates. -/
def flatMap (z : ℍ) (x : Fin m → Fin 2 → ℝ) : KCover m :=
  (z, fun i => (z : ℂ) * x i 0 + x i 1)

@[simp] theorem X_flatMap (z : ℍ) (x : Fin m → Fin 2 → ℝ) (i j) :
    X i j (flatMap z x) = x i j :=
  flat_unique z _ (x i) rfl j

theorem smooth_flatMap {T : Type*} [TopologicalSpace T] [Plots T] {t : T} {z : T → ℍ}
    {x : T → Fin m → Fin 2 → ℝ} (hz : SmoothAt z t) (hx : SmoothAt x t) :
    SmoothAt (fun t => flatMap (z t) (x t)) t :=
  hz.prodMk (regAt_pi.mpr fun i =>
    ((regAt_upper_coe.comp hz).mul ((hx.apply i).apply 0).ofReal).add
      ((hx.apply i).apply 1).ofReal)

theorem base_area_zero (b : Form ℍ) (h : base m b * area m = 0) : b = 0 := by
  apply Form.ext
  intro n q t hq
  rw [eval_zero]
  apply detect_fst (m := m)
  let p := fun w : Cn n × Vert m => flatMap (q w.1) (w.2 : Vert m)
  have hp : Tests ⊤ p (t,0) :=
    .top (smooth_flatMap (hq.smoothAt.comp regAt_fst) regAt_snd)
  have dx (i j) : evalHom hp (dX i j) = Ext.ι (cov i j) := by
    have e : (XForm i j).value ∘ p = cov i j :=
      funext fun w => by rw [Function.comp_apply, value_XForm]; unfold p; rw [X_flatMap]; rfl
    rw [evalHom_apply, dX, (XDeg ..).eval_d_deg_zero hp, e, (cov i j).fderiv]
  have ee := congrArg (evalHom hp) h
  simp only [area, map_mul, map_tupleProd, ν, dx, map_zero] at ee
  rw [evalHom_apply, base, eval_pullGlobal hp.smoothAt] at ee
  have e := b.eval_comp (q := q) (f := Prod.fst) (t := (t, (0 : Vert m))) hq regAt_fst
  rw [fderiv_fst] at e
  rw [← e]
  exact ee

theorem base_area_cancel {b b' : Form ℍ}
    (h : base m b * area m = base m b' * area m) : b = b' := by
  rw [← sub_eq_zero]
  apply base_area_zero (m := m)
  rw [map_sub, sub_mul, h, sub_self]

end OAI.NumberTheory.Transcendence.MixedTate.Kernel
