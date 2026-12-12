module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.DiskBounds
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets

/-! # Accuracy on very short steps; TransportEstimates -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves PowerSeries Real Metric

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

variable {H J B : ℝ}

namespace Build

variable [Fintype Z] [DecidableEq Z]

def bar (Z : Type u) [DecidableEq Z] (D : ℕ) (q z : ℂ) : Matrix Z (Fin D × Z) ℂ :=
  .of fun a j => if a = j.2 then (z-q)^j.1.val else 0

lemma norm_bar (D : ℕ) {q z : ℂ} (h : dist z q ≤ 1) :
    ‖bar Z D q z‖ ≤ exp D := by
  rw [← add_zero (D : ℝ)]
  refine norm_cols_exp fun j => ?_
  have e : (bar Z D q z).submatrix id (Prod.mk j) =
      (z-q)^j.val • (1 : Matrix Z Z ℂ) := by
    ext; simp [bar, Matrix.one_apply]
  rw [e, norm_smul, norm_pow, ← dist_eq_norm, exp_zero]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ dist_nonneg h)).trans
      Matrix.l2_opNorm_one_le

lemma analytic_bar (D : ℕ) (q z : ℂ) : AnalyticAt ℂ (bar Z D q) z := by
  refine Leakage.analyticAt_l2.mpr fun i j => ?_
  simp only [bar, Matrix.of_apply]
  split_ifs <;> fun_prop

variable {p q : Point A Z}

def gap (p q : Point A Z) (D : ℕ) (z : ℂ) :=
  sheetTransport p q.z D (p.move z) - bar Z D q.z z

open Filter
lemma coeff_gap (hq : segment ℝ p.z q.z ⊆ Base L) (he : p.move q.z = q)
    (D : ℕ) (i j : Fin D × Z) :
    coeff i.1.val (taylorSeries q.z (fun z => gap p q D z i.2 j)) =
      (exactTransport p q D - 1) i j := by
  have ev := p.eventually_move_move hq
  rw [he] at ev
  simp only [gap, Matrix.sub_apply]
  rw [taylorSeries_fun_sub (analytic_air_entry _ _ _ _ hq _ _)
    (Leakage.analyticAt_l2.mp (analytic_bar _ _ _) _ _), map_sub, ← coeff_exactTransport]
  congr 1
  · rw [taylorSeries_congr (show (fun z => sheetTransport p q.z D (p.move z) i.2 j) =ᶠ[nhds q.z]
         (fun z => sheetTransport p q.z D (q.move z) i.2 j) from ev.mono fun z hz => by simp only [hz])]
  · simp only [bar, Matrix.of_apply]
    split_ifs with h
    · rw [taylorSeries_fun_pow (by fun_prop), taylorSeries_fun_sub_center]
      simp [coeff_X_pow, Matrix.one_apply, Prod.ext_iff, h, Fin.ext_iff]
    · simp [Prod.ext_iff, h]

lemma GrowthBound.short (hA : 0 < A.deg) (u : GrowthBound A Z (H+1) J B)
    (hJ : H+1+1 ≤ J) (hH : 1 ≤ H)
    (hp : Core L H p.z) (hq : dist q.z p.z ≤ exp (-1000*H))
    (he : p.move q.z = q) (D : ℕ) :
    ‖exactTransport p q D - 1‖ ≤ exp (B+2 - H*D) := by
  have hp' := hp.mono (show H ≤ H+1 by linarith)
  have hq' : dist q.z p.z ≤ exp (-(H+1)) :=
    hq.trans (by rw [exp_le_exp]; linarith)
  have h : Disk p.z (H+1+1) (B+30*(H+1)*D+1) (gap p q D) := by
    intro z hz
    obtain ⟨ha,hb⟩ := u.disk hJ hp' (hp.near (by linarith) hq').1 D hp' z hz
    refine ⟨ha.sub (analytic_bar ..),
      (norm_sub_le ..).trans ((add_le_add hb ((norm_bar D ?_).trans ?_)).trans double)⟩
    · refine (dist_triangle z p.z q.z).trans ?_
      rw [dist_comm p.z q.z]
      have hz' : dist z p.z ≤ exp (-(H+1)) := hz.trans (by rw [exp_le_exp]; linarith)
      exact (add_le_add hz' hq').trans (double.trans (exp_le_one_iff.mpr (by linarith)))
    · rw [exp_le_exp]
      linarith [hd_mul hH D,u.nonneg]
  have hv (k : ℕ) (hk : k < 2*D) : tcoeff (gap p q D) p.z k = 0 := by
    ext a b
    rw [tcoeff_apply h.analytic]
    exact principal hA p q.z D a b k hk
  have h2 : Disk q.z (1000*H) (B+2 - 1500*H*D) (gap p q D) := by
    intro z hz
    rw [← neg_mul] at hz
    have dz : dist z p.z ≤ exp (-(999*H)) := (dist_triangle ..).trans
      ((add_le_add hz hq).trans (double.trans (exp_le_exp.mpr (by linarith))))
    refine ⟨(h z (dz.trans (exp_le_exp.mpr (by linarith)))).1,
      (h.high (by linarith) dz _ hv).trans ?_⟩
    rw [exp_le_exp]
    push_cast
    linarith [hd_mul hH D]
  refine (rows_disk (by linarith) h2 (coeff_gap (hp.seg hq') he D)).trans ?_
  rw [exp_le_exp]
  linarith [hd_mul hH D]

end Build
open Build

theorem TransportEstimates.of_estimates : TransportEstimates.{u} where
  laws hA := Build.laws hA
  bounds {k _ _ L A} hA H J hH := by
    obtain ⟨B,hB,s⟩ := sky.{u} A (H+1) (max J (H+1+1)) (by linarith)
    refine ⟨B+2,by positivity, fun Z _ _ => ?_⟩
    have e : H ≤ H+1 := by linarith
    specialize s Z
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q D w hp hq hw
      refine (s.bound D (hp.mono e) (hq.trans (exp_le_exp.mpr e))
        (hw.mono (le_max_left ..))).trans ?_
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hd_mul hH D]))
        (by positivity)
    · intro p q D hp hq
      refine (s.norm_trip (le_max_right ..) (hp.mono e) (hq.mono e) D).trans ?_
      rw [exp_le_exp]
      linarith [hd_mul hH D]
    · intro p q D hp hq he
      exact s.short hA (le_max_right ..) hH hp hq he D
    · intro P Q D M hp hq hp' hq' S hS z hz
      refine (s.arc (le_max_right ..) hH hp hq hp' hq' D M hS hz).trans ?_
      rw [exp_le_exp]
      linarith [hd_mul hH D]

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
