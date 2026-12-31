module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb.ClimbPerturb
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Symbol budgets for a vertical slice of a podium

Measure costs against directions affordable from imaginary price.
The vertical direction scaled by the imaginary aperture has unit
cost; a horizontal-budget direction, with the same scaling, costs
an extra factor (imaginary aperture / horizontal height). This
yields perturbation bounds in degree one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
open Lab Collapse

variable {ι : Type} {L : Lab ι} {y u : ι → ℝ} {t h μ c : ℝ} {p : Route Bool ι}

structure Budget (L : Lab ι) (p : Route Bool ι) (y : ι → ℝ) (t h : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ h
  hor_nn : L.NN (hor p)
  hor_le : L.Le (h • hor p) y
  vert_fits : L.Fits (t • vert p) y

lemma budget (safe : p.Safe (orthant Bool) L) {z w : ℂ}
    (hw : 0 < w.im) (small : w.im ≤ z.im) :
    Budget L p (Lab.im (p (Podium.pos z w))) w.im z.im := by
  have hz := hw.trans_le small
  constructor
  · exact hw
  · exact small
  · exact safe.nn (orthant_nn.mpr (by rintro (_|_) <;> simp))
  · rw [hor, ← map_smul]
    refine (safe.le ?_).trans (safe.le_im _)
    refine orthant_le.mpr ?_
    rintro (_|_) <;> simp [Podium.pos,hw.le]
  · rw [vert, ← map_smul]
    refine (safe.fits ?_).mono (safe.le_im _)
    refine ⟨orthant_le.mpr ?_,orthant_le.mpr ?_⟩ <;>
      rintro (_|_) <;> simp [Podium.pos,hw.le,hz.le]

def wallet (L : Lab ι) (y : ι → ℝ) := {u | L.Fits u y}

variable [Finite ι]

lemma op_smul (a : ℝ) (u : ι → ℝ) :
    op (a • u) = (a:ℂ) • op u := by
  rw [op, op, map_smul, LinearMap.map_smul_of_tower, Complex.coe_smul]

lemma cost_of_fit (f : L.Fits u y) : Cost (wallet L y) 1 (op u) 1 := by
  simpa [op] using Cost.one.step (show u ∈ wallet L y from f)

lemma cost_of_fit_smul (hc : 0 < c) (f : L.Fits u (c • y)) :
    Cost (wallet L y) 1 (op u) c := by
  have fit := f.smul (inv_nonneg.mpr hc.le)
  rw [inv_smul_smul₀ hc.ne'] at fit
  have g := (cost_of_fit fit).smul (c:ℂ)
  rwa [← op_smul, smul_inv_smul₀ hc.ne', mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hc] at g

namespace Budget

lemma horizontal (b : Budget L p y t h) (hm : 0 < μ)
    (f : L.Fits u (μ • hor p)) :
    Perturb (wallet L y) (t/h) 1 0 (op ((-t) • u)) μ := by
  have ht := b.pos
  have hh := ht.trans_le b.small
  have e := mul_pos (div_pos ht hh) hm
  have fit : L.Fits ((-t) • u) ((t/h*μ) • y) := by
    refine Fits.mono ?_ (b.hor_le.smul e.le)
    rw [smul_smul,show t/h * μ * h = t*μ by field_simp, mul_smul, neg_smul]
    exact (f.smul ht.le).neg
  refine ⟨Cost.zero.mono hm.le,(cost_of_fit_smul e fit).mono ?_,?_⟩
  · exact mul_le_of_le_one_left hm.le (div_le_one_of_le₀ b.small hh.le)
  · simpa [op] using cost_of_fit_smul e fit.neg

lemma vertical (b : Budget L p y t h) (hc : 0 < c) :
    Perturb (wallet L y) (t/h) 1 (op ((-t) • vert p)) (op ((-t) • ξ p c)) (1+c) := by
  have cost : Cost (wallet L y) 1 (op ((-t) • vert p)) 1 := by
    rw [neg_smul]; exact cost_of_fit b.vert_fits.neg
  have hh := div_pos b.pos (b.pos.trans_le b.small)
  have v : Perturb (wallet L y) (t/h) 1 (op ((-t) • vert p)) (op ((-t) • vert p)) 1 :=
    ⟨cost,cost,by rw [sub_self]; exact Cost.zero.mono (by positivity)⟩
  simpa [op, ξ, sub_eq_add_neg, smul_add] using
    v.add (b.horizontal hc (b.hor_nn.smul hc.le).fits.neg)

end Budget
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
