module

public import OAI.NumberTheory.Langlands.GM.Steady
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Peak centralization from maximizing correlation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


open Filter Topology
open scoped ComplexOrder Matrix.Norms.Operator

private lemma second {f : ℝ → ℝ} (hm : IsLocalMax f 0) (hc : ContinuousAt f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra! h
  have hm' := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have e : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm, hm'] with _ h₁ h₂
    exact le_antisymm h₁ h₂
  rw [e.deriv.deriv_eq] at h
  simp at h

private lemma variations (P Z X : A)
    (h : ∀ t : ℝ, (adG (uexp ((t : ℂ) • X)) Z * P).trace.re ≤ (Z * P).trace.re) :
    ((X*Z-Z*X) * P).trace.re = 0 ∧
      ((X*(X*Z-Z*X) - (X*Z-Z*X)*X) * P).trace.re ≤ 0 := by
  let f (Y : A) (t : ℝ) := (adG (uexp ((t : ℂ) • X)) Y * P).trace.re
  have d (Y t) : HasDerivAt (f Y) (f (X*Y-Y*X) t) t := by
    have hd : HasDerivAt Complex.ofReal 1 t := by
      simpa using! (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
    have a := (derivAd X Y _).scomp t hd
    rw [one_smul] at a
    let L := Complex.reCLM.comp (traceLinearMap ι ℝ ℂ).toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt t (a.mul_const P)
  have hm : IsLocalMax (f Z) 0 :=
    Eventually.of_forall fun t => by simpa [f, adG_one] using h t
  have h₂ := second hm (d Z 0).continuousAt
  rw [show deriv (f Z) = _ from funext fun t => (d Z t).deriv, (d _ 0).deriv] at h₂
  simpa [f, adG_one] using And.intro (hm.hasDerivAt_eq_zero (d Z 0)) h₂

private lemma sign_dom (hd : Diadem G) (w : Weight G)
    (h : ∀ X, Tangent G X → Xᴴ = -X → let Z := dHt (htOf w)
      ((X*(X*Z-Z*X) - (X*Z-Z*X)*X) * peak G).trace.re ≤ 0) : Dominant w := by
  intro α ha
  obtain ⟨E, he, hne⟩ := ha.vector
  have he' := he.adj hd
  let X := E-Eᴴ
  let Z := dHt (htOf w)
  let c : ℂ := htOf w α
  have hb : X*Z-Z*X = (-c) • (E+Eᴴ) := by
    have e₁ := Shift.iff_dHt.mp he.shift (htOf w)
    have e₂ := Shift.iff_dHt.mp he'.shift (htOf w)
    rw [map_neg, neg_smul] at e₂
    rw [smul_add, neg_smul, neg_smul, ← e₁, ← e₂]
    unfold X Z
    noncomm_ring
  have ht : Tangent G X := hd.cut.space.sub_mem he.tan he'.tan
  have hi := h X ht (by simp [X])
  dsimp only at hi
  have hc : X * (E+Eᴴ) - (E+Eᴴ) * X = (2:ℂ) • (E*Eᴴ-Eᴴ*E) := by
    rw [two_smul]
    unfold X
    noncomm_ring
  rw [hb, mul_smul_comm, smul_mul_assoc, ← smul_sub, hc, he.bracket_opposite hd he',
    smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul, trace_smul,
    peak, hd.cut.trace_height, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hi
  by_contra! hn
  have hn' : 0 < -c := by
    rw [wdot_comm] at hn
    rw [Complex.pos_iff]
    simp [c, htOf_apply, hn]
  have hp : 0 < htOf (summit G) α := by
    simpa [Complex.pos_iff, htOf_apply, high] using ha.up
  have := mul_pos hn' (mul_pos (show (0:ℂ) < 2 by norm_num) (mul_pos (trace_pos hne) hp))
  exact (Complex.pos_iff.mp this).1.not_ge hi

def peakCorr (G : Subgroup Aˣ) (a : Aˣ) : ℝ :=
  (adG a (peak G) * peak G).trace.re

lemma peakOpt (hd : Diadem G) (ha : a ∈ G)
    (hadj : (adG a (peak G))ᴴ = adG a (peak G))
    (h : ∀ X, Tangent G X → Xᴴ = -X →
      ∀ t : ℝ, peakCorr G (uexp ((t : ℂ) • X) * a) ≤ peakCorr G a) :
    adG a (peak G) = peak G := by
  let Z := adG a (peak G)
  have hz : Tangent G Z := hd.cut.tangent_peak.conj ha
  simp only [peakCorr, adG_mul] at h
  have v (X) (hx : Tangent G X) (hX : Xᴴ = -X) := variations (peak G) Z X (h X hx hX)
  have diag : Z.IsDiag := by
    apply central_summit hd hz
    let X := peak G * Z - Z * peak G
    have hX : Xᴴ = -X := by simp [X, Z, hadj, peak_adj]
    apply sub_eq_zero.mp
    change X = 0
    by_contra hne
    have e := (v X (hd.cut.bracket hd.cut.tangent_peak hz) hX).1
    rw [trace_BR, ← neg_sub, ← hX] at e
    exact (Complex.pos_iff.mp (trace_pos hne)).1.ne' e
  obtain ⟨θ, ht⟩ := twirl_of_peak_diag hd ha diag
  refine ht.peak_of_dominant hd (sign_dom hd _ fun X hx hX => ?_)
  rw [← ht.ad_height hd.cut]
  exact (v X hx hX).2
