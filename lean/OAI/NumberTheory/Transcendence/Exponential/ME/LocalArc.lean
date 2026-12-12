module

public import OAI.NumberTheory.Transcendence.Exponential.ME.State
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # Local arc for jets

At any scaled point with A (scaled E₄) nonzero, we use the following
analytic local parametrization. Vary z and s so that A stays constant,
B (scaled E₆) moves as
  B + (B²−A³)t.
Then the frame equations have a particularly simple Fuchsian form
(matrix pencil at the derivative term).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

namespace Point

variable {p : ℂ → Point} {t : ℂ}

structure Arc (p : ℂ → Point) (t : ℂ) : Prop where
  z : AnalyticAt ℂ (fun w => ((p w).z : ℂ)) t
  s : AnalyticAt ℂ (fun w => (p w).s) t
  ne : (p t).s ≠ 0

namespace Arc

variable (hp : Arc p t)
include hp

lemma eventually : ∀ᶠ w in 𝓝 t, Arc p w := by
  filter_upwards [hp.z.eventually_analyticAt, hp.s.eventually_analyticAt,
    hp.s.continuousAt.eventually_ne hp.ne] with _ h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma holo {f : ℍ → ℂ} (hf : MDiff f) :
    AnalyticAt ℂ (fun w => f (p w).z) t := by
  simpa [Function.comp_def] using (an hf (p t).z).comp (f := fun w => ((p w).z : ℂ)) hp.z

lemma analytic_A : AnalyticAt ℂ (fun w => (p w).A) t :=
  (hp.s.pow _).mul (hp.holo (ModularFormClass.holo E₄))

lemma analytic_B : AnalyticAt ℂ (fun w => (p w).B) t :=
  (hp.s.pow _).mul (hp.holo (ModularFormClass.holo E₆))

lemma analytic_x (v : Frame) : AnalyticAt ℂ (fun w => ((p w).state v).x) t :=
  (hp.s.inv hp.ne).mul (hp.holo (log_xFn v).holo)

lemma analytic_y (v : Frame) : AnalyticAt ℂ (fun w => ((p w).state v).y) t :=
  hp.s.mul (hp.holo (log_bFn v).holo)

private def dz (p : ℂ → Point) (t : ℂ) := deriv (fun w => ((p w).z : ℂ)) t

private lemma chain {f : ℍ → ℂ} {d} (hf : HasDerivAt (f ∘ ofComplex) d (p t).z) :
    HasDerivAt (fun w => f (p w).z) (d * dz p t) t := by
  simpa [Function.comp_def] using! hf.comp t hp.z.differentiableAt.hasDerivAt

private def ds (p : ℂ → Point) (t : ℂ) := deriv (fun w => (p w).s) t

private def U (p : ℂ → Point) (t : ℂ) :=
  ds p t / (p t).s + ω / 12 * E2 (p t).z * dz p t

private def V (p : ℂ → Point) (t : ℂ) := ω / 12 * dz p t / (p t).s ^ 2

private lemma hasDerivAt_s : HasDerivAt (fun w => (p w).s) (ds p t) t :=
  hp.s.differentiableAt.hasDerivAt

private lemma deriv_A :
    deriv (fun w => (p w).A) t = 4 * (U p t * (p t).A - V p t * (p t).B) := by
  unfold A B U V
  rw [((hp.hasDerivAt_s.fun_pow 4).fun_mul (hp.chain (hasDerivAt_E4 _))).deriv]
  field_simp [hp.ne]
  ring

private lemma deriv_B :
    deriv (fun w => (p w).B) t = 6 * (U p t * (p t).B - V p t * (p t).A^2) := by
  unfold A B U V
  rw [((hp.hasDerivAt_s.fun_pow 6).fun_mul (hp.chain (hasDerivAt_E6 _))).deriv]
  field_simp [hp.ne]
  ring

private lemma hasDerivAt_xFn (v : Frame) :
    HasDerivAt (fun w => xFn v (p w).z) (ω * dz p t * v.2) t :=
  ((hp.z.differentiableAt.hasDerivAt.const_mul (ω)).mul_const v.2).const_add v.1

private lemma deriv_x (v : Frame) :
    deriv (fun w => ((p w).state v).x) t =
      -(U p t) * ((p t).state v).x + V p t * ((p t).state v).y := by
  dsimp only [state, U, V, bFn]
  rw [((hp.hasDerivAt_s.fun_inv hp.ne).fun_mul (hp.hasDerivAt_xFn v)).deriv]
  field_simp [hp.ne]
  ring

private lemma deriv_y (v : Frame) :
    deriv (fun w => ((p w).state v).y) t =
      U p t * ((p t).state v).y - V p t * (p t).A * ((p t).state v).x := by
  dsimp only [state, U, V, bFn, A]
  rw [(hp.hasDerivAt_s.fun_mul (((hp.chain (hasDerivAt_E2 _)).fun_mul
    (hp.hasDerivAt_xFn v)).add_const _)).deriv]
  field_simp [hp.ne]
  ring

end Arc

def K (P : Point) := P.B^2 - P.A^3

lemma K_ne {P : Point} (hs : P.s ≠ 0) : P.K ≠ 0 := by
  have : P.K = P.s^12 * (-1728) * discriminant P.z := by
    rw [K, B, A, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs) (by norm_num)) (discriminant_ne_zero _)

namespace Arc

lemma jac (hp : Arc p t) (ha : deriv (fun w => (p w).A) t = 0) :
    (2 * (p t).s^2 * (p t).A) * deriv (fun w => (p w).B) t =
      (p t).K * (ω) * deriv (fun w => ((p w).z : ℂ)) t := by
  have eq : (p t).A * deriv (fun w => (p w).B) t = 6 * V p t * (p t).K := by
    rw [hp.deriv_A] at ha
    rw [hp.deriv_B, K]
    linear_combination (3/2 * (p t).B) * ha
  rw [mul_assoc, eq, V, dz]
  field_simp [hp.ne]
  ring

lemma system (hp : Arc p t) (ha : deriv (fun w => (p w).A) t = 0) (v : Frame) :
    let x w := ((p w).state v).x
    let y w := ((p w).state v).y
    let b' := deriv (fun w => (p w).B) t
    (p t).B * deriv x t - (p t).A * deriv y t = -b'/6 * x t ∧
    (p t).B * deriv y t - (p t).A^2 * deriv x t = b'/6 * y t := by
  dsimp only
  rw [hp.deriv_A] at ha
  rw [hp.deriv_B, hp.deriv_x, hp.deriv_y]
  constructor
  · linear_combination -(((p t).state v).y / 4) * ha
  · linear_combination (p t).A * ((p t).state v).x / 4 * ha

lemma comp {f : ℂ → ℂ} (hp : Arc p (f t)) (hf : AnalyticAt ℂ f t) : Arc (p ∘ f) t :=
  ⟨hp.z.comp hf, hp.s.comp hf, hp.ne⟩

end Arc

/-- Normalized arc based at P. -/
structure LocalArc (p : ℂ → Point) (P : Point) : Prop extends Arc p 0 where
  zero : p 0 = P
  a : (fun t => (p t).A) =ᶠ[𝓝 0] fun _ => P.A
  b : (fun t => (p t).B) =ᶠ[𝓝 0] fun t => P.B + P.K * t

private lemma solve {f g : ℂ → ℂ} {x t : ℂ}
    (hf : AnalyticAt ℂ f x) (hne : deriv f x ≠ 0)
    (hg : AnalyticAt ℂ g t) (he : g t = f x) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h t ∧ h t = x ∧ (f ∘ h) =ᶠ[𝓝 t] g := by
  let r := hf.hasStrictDerivAt.localInverse _ _ _ hne
  refine ⟨r ∘ g, (show AnalyticAt ℂ r (g t) by rw [he]; exact hf.analyticAt_localInverse hne).comp hg,
    ?_, ?_⟩
  · rw [Function.comp_apply, he]
    exact HasStrictFDerivAt.localInverse_apply_image ..
  · have ht : Tendsto g (𝓝 t) (𝓝 (f x)) := he ▸ hg.continuousAt.tendsto
    exact ht.eventually (hf.hasStrictDerivAt.eventually_right_inverse hne)

variable {P : Point}

lemma exists_arc (hs : P.s ≠ 0) (ha : E₄ P.z ≠ 0) : ∃ p, LocalArc p P := by
  -- First vary z, adjusting scale by the inverse function theorem to keep A fixed.
  have f4 := an (ModularFormClass.holo E₄) P.z
  have h4 : (E₄ ∘ ofComplex) P.z ≠ 0 := by simpa
  obtain ⟨s, abs_s, s0, seq⟩ :=
    solve (f := fun s => s^4) (x := P.s) (by fun_prop)
      (by simp [hs]) (analyticAt_const (v := P.A) |>.div f4 h4)
      (by simpa [A] using mul_div_cancel_right₀ (P.s^4) ha)
  let q (w : ℂ) : Point := ⟨ofComplex w, s w⟩
  have q0 : q P.z = P := Point.ext (ofComplex_apply _) s0
  have qz : (fun w => ((q w).z : ℂ)) =ᶠ[𝓝 (P.z : ℂ)] id := by
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds P.z.im_pos)] with w hw
    change (ofComplex w : ℂ) = w
    rw [ofComplex_apply_of_im_pos hw]
  have arc : Arc q P.z :=
    ⟨analyticAt_id.congr qz.symm, abs_s, by rw [q0]; exact hs⟩
  have qa : (fun w => (q w).A) =ᶠ[𝓝 (P.z : ℂ)] fun _ => P.A := by
    filter_upwards [f4.continuousAt.eventually_ne h4, seq] with w hw he
    exact (eq_div_iff hw).mp he

  -- Then B has nonzero derivative, so we reparametrize.
  have ne : deriv (fun w => (q w).B) P.z ≠ 0 := by
    intro he
    have h := arc.jac (by rw [qa.deriv_eq]; simp)
    rw [he, mul_zero, qz.deriv_eq, deriv_id, q0, mul_one] at h
    exact mul_ne_zero (K_ne hs) two_pi_I_ne_zero h.symm
  obtain ⟨f, hf, f0, feq⟩ := solve (g := fun t => P.B + P.K * t) (t := 0)
    arc.analytic_B ne (by fun_prop) (by simp [q0])
  rw [← f0] at arc qa q0
  exact ⟨q ∘ f, arc.comp hf, q0, qa.comp_tendsto hf.continuousAt.tendsto, feq⟩

lemma LocalArc.deriv_z (hp : LocalArc p P) :
    deriv (fun w => ((p w).z : ℂ)) 0 = 2 * P.s^2 * P.A / (ω) := by
  have h := hp.jac (by rw [hp.a.deriv_eq]; simp)
  have hd : deriv (fun w => (p w).B) 0 = P.K := by rw [hp.b.deriv_eq]; simp
  rw [hd, hp.zero] at h
  rw [eq_div_iff two_pi_I_ne_zero]
  apply mul_left_cancel₀ (K_ne (hp.zero ▸ hp.ne))
  linear_combination -h

lemma LocalArc.equation (hp : LocalArc p P) (v : Frame) :
    let x w := ((p w).state v).x
    let y w := ((p w).state v).y
    ∀ᶠ t in 𝓝 (0 : ℂ),
      (P.B + P.K * t) * deriv x t - P.A * deriv y t = -P.K/6 * x t ∧
      (P.B + P.K * t) * deriv y t - P.A^2 * deriv x t = P.K/6 * y t := by
  dsimp only
  filter_upwards [hp.eventually, hp.a, hp.b, hp.a.deriv, hp.b.deriv]
    with t ht ha hb ha' hb'
  have da : deriv (fun w => (p w).A) t = 0 := by rw [ha']; simp
  have db : deriv (fun w => (p w).B) t = P.K := by rw [hb']; simp
  simpa only [ha, hb, db] using ht.system da v

end Point
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
