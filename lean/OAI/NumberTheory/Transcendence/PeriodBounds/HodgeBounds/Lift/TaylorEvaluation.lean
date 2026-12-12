module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Algebra
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets

/-!
# Rectangular Taylor gates as read-out of sections

*Arithmetic estimates* H.4/K.3 and *p-adic Schanuel* §9. Analytic jet calculus. Proof side.

Using/adapting OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets. Also uses Crown.Stack and Shared.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open Matrix PowerSeries Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
open OAI.NumberTheory.Transcendence.Schanuel.Leakage (analyticAt_l2 coeff_taylor_scale)

variable {U V W : Type} {d : ℕ}

lemma expansion_congr {f g : ℂ → Matrix U V ℂ} (h : f =ᶠ[𝓝 0] g) :
    expansion f = expansion g :=
  Matrix.ext fun _ _ => taylorSeries_congr (h.mono fun _ hz => by simp [hz])

lemma expansion_const (A : Matrix U V ℂ) :
    expansion (fun _ => A) = A.map C :=
  Matrix.ext fun _ _ => taylorSeries_const ..

lemma expansion_constantCoeff (f : ℂ → Matrix U V ℂ) :
    (expansion f).map constantCoeff = f 0 :=
  OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets.expansion_constant f

lemma peel_apply (f : ℂ → Matrix U V ℂ) (i : U × Fin d) (j : V) :
    peel d f i j = coeff i.2 (taylorSeries 0 (fun z => f z i.1 j)) := rfl

lemma peel_congr {f g : ℂ → Matrix U V ℂ} (h : f =ᶠ[𝓝 0] g) : peel d f = peel d g := by
  rw [peel, peel, expansion_congr h]

variable [Fintype U] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

lemma peel_sub {f g : ℂ → Matrix U V ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    peel d (fun z => f z - g z) = peel d f - peel d g := by
  ext i j
  simp [peel_apply, taylorSeries_fun_sub (analyticAt_l2.mp hf _ _) (analyticAt_l2.mp hg _ _)]

section
variable {f : ℂ → Matrix U V ℂ} {g : ℂ → Matrix V W ℂ}

lemma analytic_mul {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun t => f t * g t) z :=
  OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets.analytic_mul hf hg

lemma expansion_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    expansion (fun z => f z * g z) = expansion f * expansion g :=
  OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets.expansion_mul hf hg

lemma peel_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    peel d (fun z => f z * g z) = jetMat d (expansion f) * peel d g := by
  rw [peel, expansion_mul hf hg, jetCols_mul]
  rfl

lemma peel_right (hf : AnalyticAt ℂ f 0) (A : Matrix V W ℂ) :
    peel d (fun z => f z * A) = peel d f * A := by
  rw [peel, expansion_mul hf analyticAt_const, expansion_const, peel]
  ext
  simp [mul_apply, coeff_mul_C]

end

variable [DecidableEq U]

omit [Fintype U] in
lemma onModes_stretch (d : ℕ) (t : ℂ) :
    onModes U (stretch d t) = diagonal fun i => t ^ i.2.val := by
  rw [onModes, stretch, ← diagonal_one, diagonal_kronecker_diagonal]
  simp

lemma peel_scale {f : ℂ → Matrix U V ℂ} (hf : AnalyticAt ℂ f 0) (t : ℂ) :
    peel d (fun z => f (t * z)) = onModes U (stretch d t) * peel d f := by
  ext i j
  rw [onModes_stretch, diagonal_mul, peel_apply, peel_apply,
    ← coeff_taylor_scale (analyticAt_l2.mp hf _ _)]
  simp only [mul_comm t]

lemma analytic_hor (z : ℂ) : AnalyticAt ℂ (hor U d) z :=
  analyticAt_l2.mpr fun _ j => (analyticAt_id.pow j.2.val).mul analyticAt_const

omit [Fintype U] in
lemma peel_hor_add (m d : ℕ) (δ : ℂ) :
    peel m (fun z => hor U d (δ + z)) = onModes U (translateMat m d δ) := by
  ext i j
  have h := taylorSeries_polynomial δ (Polynomial.X ^ j.2.val)
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [peel_apply, onModes, kroneckerMap_apply, translateMat, of_apply]
  simp only [hor, of_apply, mul_comm _ ((1 : Matrix U U ℂ) i.1 j.1)]
  rw [taylorSeries_const_mul, taylorSeries_comp_const_add 0 δ (fun z => z ^ j.2.val),
    add_zero, h, coeff_C_mul, Polynomial.coeff_coe]

lemma peel_hor_affine (m d : ℕ) (δ t : ℂ) :
    peel m (fun z => hor U d (δ + t * z)) = onModes U (turn m d δ t) := by
  have h : AnalyticAt ℂ (fun z => hor U d (δ + z)) 0 :=
    (analytic_hor _).comp (analyticAt_const.add analyticAt_id)
  rw [peel_scale h, peel_hor_add, onModes_mul]
  rfl

omit [Fintype U] in
lemma peel_hor (d : ℕ) : peel d (hor U d) = 1 := by
  simpa [onModes_one] using (peel_hor_add (U := U) d d 0)

omit [DecidableEq U] in
lemma jetMat_eq_peel {f : ℂ → Matrix U V ℂ} (hf : AnalyticAt ℂ f 0) :
    jetMat d (expansion f) = peel d (fun z => f z * hor V d z) := by
  rw [peel_mul hf (analytic_hor _), peel_hor, Matrix.mul_one]

lemma analytic_dye (A : Matrix V U ℂ⟦X⟧) (z : ℂ) : AnalyticAt ℂ (dye d A) z :=
  analytic_mul (analytic_hor _) analyticAt_const

lemma peel_dye_affine (m d : ℕ) (δ t : ℂ) (A : Matrix V U ℂ⟦X⟧) :
    peel m (fun z => dye d A (δ + t * z)) = onModes V (turn m d δ t) * jetMat d A := by
  unfold dye
  rw [peel_right, peel_hor_affine]
  exact (analytic_hor _).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))

lemma peel_canvas_local (m d : ℕ) (δ t : ℂ) (A : Matrix V U ℂ⟦X⟧)
    {f : ℂ → Matrix U V ℂ} (hf : AnalyticAt ℂ f 0) :
    peel m (fun z => f z * dye d A (δ + t * z)) = weave d m δ t A (expansion f) := by
  rw [peel_mul hf, peel_dye_affine, weave, Matrix.mul_assoc]
  exact (analytic_dye _ _).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))

/-- Read a polynomial after changing coordinates. -/
lemma peel_packet (m : ℕ) (δ t : ℂ) (H : Matrix (U × Fin d) V ℂ) :
    peel m (fun z => hor U d (δ + t * z) * H) = onModes U (turn m d δ t) * H := by
  rw [peel_right, peel_hor_affine]
  exact (analytic_hor _).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))

lemma jetMat_scale {f : ℂ → Matrix U V ℂ} (hf : AnalyticAt ℂ f 0) (t : ℂ) :
    jetMat d (expansion (fun z => f (t * z))) * onModes V (stretch d t) =
      onModes U (stretch d t) * jetMat d (expansion f) := by
  have a : AnalyticAt ℂ (fun z => t * z) 0 := analyticAt_const.mul analyticAt_id
  have b := analytic_hor (U := V) (d := d) 0
  have af : AnalyticAt ℂ (fun z => f (t * z)) 0 :=
    AnalyticAt.comp (by simpa using hf) a
  have ah : AnalyticAt ℂ (fun z => hor V d (t * z)) 0 :=
    (analytic_hor _).comp a
  rw [jetMat_eq_peel hf, ← peel_scale (analytic_mul hf b), peel_mul af ah,
    peel_scale b, peel_hor, Matrix.mul_one]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
