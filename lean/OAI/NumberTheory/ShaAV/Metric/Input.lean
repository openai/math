module
public import OAI.NumberTheory.ShaAV.Metric.Group
import OAI.NumberTheory.ShaAV.Metric.Rat
import OAI.NumberTheory.ShaAV.Metric.Distortion

/-!
# Raw adelic bounds for AV

Apply projective distortion bounds to multiplication and to the
map (x,y) ↦ (x+y,x-y), obtaining the metric input used in the construction.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace SAV.AV

variable (X : AV)

@[expose] def mulRatio (w : World) (n : ℤ) (x : X) : ℝ :=
  w.v (X.normer n x) * X.size w (n • x) / X.size w x ^ (n.natAbs ^ 2)

@[expose] def addRatio (w : World) (x y : X) : ℝ :=
  w.v (X.para x y) * (X.size w (x+y) * X.size w (x-y)) /
    (X.size w x * X.size w y) ^ 2

/-- Raw metric distortion bounds at a world. -/
structure MetricInput (w : World) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  dupBounds (x : X) : C⁻¹ ≤ X.mulRatio w 2 x ∧ X.mulRatio w 2 x ≤ C
  mulBounds (n : ℤ) : ∃ b : ℝ, 1 ≤ b ∧ ∀ x, b⁻¹ ≤ X.mulRatio w n x ∧ X.mulRatio w n x ≤ b
  addBounds (x y : X) : C⁻¹ ≤ X.addRatio w x y ∧ X.addRatio w x y ≤ C
  const [Mist.Ultra w.v] (x y : X) : X.chord w x y < C⁻¹ →
    X.mulRatio w 2 x = X.mulRatio w 2 y
  dup (i d) : w.v ((X.dup i).coeff d) ≤ C
  addPoly (i j d) : w.v ((X.addPoly i j).coeff d) ≤ C
  add (x y x' y' : X) :
    X.chord w (x+y) (x'+y') ≤ C * max (X.chord w x x') (X.chord w y y')

lemma exists_metricInput [X.Standard] [X.Algebraic] :
    ∃ c : Slack, ∀ w, X.MetricInput w (c w) := by
  choose cm hm using fun n : ℤ =>
    X.exists_distortion X (n.natAbs ^ 2) (n • ·) (X.normer n) (X.mulPoly n)
      X.defined_alg.pv (X.normer_ne_zero n)
      (X.mulPoly_homogeneous n) (X.mulPoly_eval n)
      (X.defined_alg.mulPoly_coeff_mem n)
  obtain ⟨ca, ha⟩ := (X.prod X).exists_distortion (X.prod X) 2
    (fun p => (p.1+p.2, p.1-p.2)) (fun p => X.para p.1 p.2)
    (fun i => X.addPoly (ofLex i).1 (ofLex i).2)
    (X.defined_alg.pv.prod X.defined_alg.pv)
    (fun p => X.para_ne_zero p.1 p.2)
    (fun _ => X.addPoly_homogeneous ..)
    (fun p i => (X.addPoly_eval p.1 p.2 _ _).trans (mul_assoc ..))
    (fun _ => X.defined_alg.addPoly_coeff_mem _ _)
  let c := cm 2 * ca * (Slack.arch 2)^2
  refine ⟨c, fun w => ?_⟩
  have hcm : cm 2 w ≤ c w := by unfold c; mist only
  have hca : ca w ≤ c w := by unfold c; mist only
  refine ⟨c.one_le w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨(inv_anti₀ ((cm 2).pos _) hcm).trans ((hm 2 w).1.lower x),
      ((hm 2 w).1.upper x).trans hcm⟩
  · exact fun n => ⟨_, (cm n).one_le _, fun x =>
      ⟨(hm n w).1.lower x, (hm n w).1.upper x⟩⟩
  · intro x y
    have hl := (ha w).1.lower (x,y)
    have hu := (ha w).1.upper (x,y)
    rw [X.size_prod, X.size_prod] at hl hu
    exact ⟨(inv_anti₀ (ca.pos _) hca).trans hl, hu.trans hca⟩
  · intro _ x y h
    exact (hm 2 w).1.const x y (h.trans_le (inv_anti₀ ((cm 2).pos _) hcm))
  · exact fun i d => ((hm 2 w).2 i d).trans hcm
  · exact fun i j d => ((ha w).2 (toLex (i,j)) d).trans hca
  · intro x y x' y'
    have h := (ha w).1.chord (x,y) (x',y')
    have hp := X.le_chord_prod X w (x+y,x-y) (x'+y',x'-y')
    have hq := X.chord_prod_le X w (x,y) (x',y')
    simp only at h hp hq
    unfold c
    mist only [h, hp, hq]

namespace MetricInput

variable {X} {w : World} {C : ℝ} (h : X.MetricInput w C)
include h

lemma gap_le (x y : X) : X.gap w x y ≤ C * X.chord w x y :=
  X.gap_le w fun z => by simpa [max_eq_left (X.chord_nonneg ..)] using h.add x z y z

omit h in
lemma gap_eq (h : X.MetricInput w 1) (x y : X) : X.gap w x y = X.chord w x y := by
  mist only [h.gap_le x y]

end MetricInput

end SAV.AV
