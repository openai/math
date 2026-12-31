module

public import OAI.NumberTheory.Langlands.Probe.RFAPI.ProbeRF
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Tilt
public import OAI.NumberTheory.Langlands.Probe.VerticalAPI
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Rays.Criterion
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Price.Regular
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Unary RF via the tilt criterion
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open LatticeModifications Lab DG

section

variable {C : TriCat.{0}} {d : ℕ} {V : ℂ → Price C}

private theorem rise_affine {W : ℝ → Price C} {k a b} (h : Price.Rise W k)
    (ha : 0 ≤ a) (hb : 0 < b) : Price.Rise (fun t => W (a+t*b)) k := by
  have p {t : ℝ} (ht : 0 < t) : 0 < a+t*b := by positivity
  have m : Monotone fun t => a+t*b := by intro x y le; dsimp; gcongr
  constructor
  · exact h.K_nonneg
  · exact fun _ _ g f => h.mono (p g) (m f)
  · exact fun _ _ g f => h.charge (p g) (m f)
  · exact fun _ _ g f => h.test (p g) (m f)
  · intro s t u hs le le' X
    apply le_of_mul_le_mul_left _ hb
    have r := h.speed (p hs) (m le) (m le') X
    linear_combination r

private theorem slide {u v : ℂ} {s a m : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (h : ‖↑(a+s)*u + v‖ ≤ m) (k : ‖v‖ ≤ m) :
    ‖↑s*u + v‖ ≤ m := by
  apply le_of_mul_le_mul_left _ (show 0 < a+s by positivity)
  rw [← Real.norm_of_nonneg (show 0 ≤ a+s by positivity), ← norm_smul,
      show (a+s) • (↑s*u+v) = a • v + s • (↑(a+s)*u + v) by
        simp [Complex.real_smul]; ring]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul]
  simp only [Real.norm_of_nonneg ha, Real.norm_of_nonneg hs.le]
  rw [Real.norm_of_nonneg (add_nonneg ha hs.le), add_mul]
  gcongr

open Polynomial in
private theorem vertical_affine (v : Vertical d V) {a : ℂ} {b : ℝ}
    (ha : 0 ≤ a.im) (hb : 0 < b) : Vertical d (fun z => V (a + z*b)) := by
  obtain ⟨f,g⟩ := v.poly
  have m {z : ℂ} (hz : 0 < z.im) : 0 < (a + z*b).im := by
    simp
    positivity
  refine ⟨⟨fun x => (f x).comp (Polynomial.C a + X * Polynomial.C (b:ℂ)), ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact g.continuousOn.comp (f := fun z => a + z*b) (by fun_prop) (fun _ hz => m hz)
  · intro z hz x
    simpa only [eval_comp,eval_add,eval_mul,eval_C,eval_X] using g.eval (m hz) x
  · intro x
    apply natDegree_comp_le.trans
    have : (Polynomial.C a + X * Polynomial.C (b:ℂ)).natDegree ≤ 1 := by
      apply (natDegree_add_le ..).trans
      refine max_le (by simp) (natDegree_mul_le.trans (by simp))
    exact (Nat.mul_le_mul (g.deg x) this).trans (by simp)
  · intro z hz x
    let y := a + z*b
    have der := ((f x).hasDerivAt y).congr_of_eventuallyEq
      (f₁ := fun w => (V w).Z x)
      (by
        filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds (m hz))]
          with _ hw using (g.eval hw x).symm)
    have dz : HasDerivAt (fun t : ℂ => a+t*b) (b:ℂ) z := by
      simpa using ((hasDerivAt_id' z).mul_const (b:ℂ)).const_add a
    have dc := der.comp_of_eq z dz rfl
    dsimp only [Function.comp_def] at dc ⊢
    rw [dc.deriv, show ∀ u : ℂ, 2 * z.im * (u * b) = ↑(z.im * b) * (2*u) from
        fun _ => by push_cast; ring]
    apply slide (by positivity) ha
    · rw [← mul_assoc, mul_comm _ 2, ← der.deriv,
        show a.im + z.im*b = y.im by simp [y]]
      exact v.initial (m hz) x
    · rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), one_mul]
      exact mul_le_mul_of_nonneg_left (Price.norm_Z_le_mass ..) (by positivity)
  · intro x
    simp_rw [show ∀ t, a + Complex.mk x t * b = Complex.mk (a.re+x*b) (a.im+t*b) by
      intro t; apply Complex.ext <;> simp]
    exact rise_affine (v.rise _) ha hb

end

namespace RFProof

variable [PricingAPI] {C : DGCat.{0}} [Stable C] (d : ℕ)
  (P : {p : Price C.triCat // p.Complete})

private def chart :
    (orthant Unit).Chart (cat ℚ (one d) C).triCat where
  price := price (one d) P
  χ X := ((model (one d) P).charge X).choose

private theorem bench [VerticalAPI] : (chart d P).Bench d := by
  refine Chart.Rays.bench ⟨fun _ => (complete _ _ _).regular, (model _ _).continuousOn,
    fun {z} hz X => ((model _ _).charge X).choose_spec.2.2 z hz, ?_⟩
  intro x u v hu hv
  let a := rc (qr x) + ic (qr u)
  have key (w : ℂ) :
      rc (qr x) + ic (qr u) + w • rc (qr v) = pt (a () + w * qr v ()) :=
    funext (by rintro ⟨⟩; rfl)
  have ha : 0 < (a ()).im := by
    change 0 < im (rc (qr x) + ic (qr u)) ()
    simpa only [map_add, im_rc, im_ic, zero_add] using hu ()
  refine ⟨d,le_rfl,?_⟩
  simp_rw [key]
  exact vertical_affine (vertical d P) ha.le (hv ())

private theorem tilt [FundingAPI] (x : ℚ) :
    Tilt (chart d P) d P.val (vert C (corner (one d) (pt x))) (pt (-↑x)) (pt 1) := by
  let z (τ : ℂ) := pt (-(x:ℂ)) + τ • rc (pt 1)
  have val (τ : ℂ) (i) : z τ i = τ - x := by simp [z,pt,sub_eq_add_neg,add_comm]
  have mem {τ : ℂ} (ht : 0 < τ.im) : z τ ∈ upper := fun i => by simpa [val]
  have ang (τ : ℂ) (i) : angle (z τ i) (real (pt x) i) = angle τ 0 := by
    simp [angle,val,real,pt]
  constructor
  · exact (orthant_ctube).mpr (by simp [pt])
  · exact fun _ => zero_lt_one
  · intro X
    rw [show -(pt (-(x:ℂ))) = fun i => ((pt x i):ℂ) by ext; simp [pt]]
    exact ((model _ _).charge X).choose_spec.2.1 (pt x)
  · intro τ ht p X f
    rw [show (d:ℝ) * angle τ 0 = right (one d) (z τ) (real (pt x)) by
      simp [right,ang,one]]
    exact (model _ _).eval_ge (mem ht) _ f
  · intro τ ht p X f
    rw [show (d:ℝ) * (1-angle τ 0) = left (one d) (z τ) (real (pt x)) by
      simp [left,ang,one]]
    exact (model _ _).eval_low (mem ht) _ f
  · intro c _
    refine ⟨_,((gauge (one d)).eval_pos c).le, fun τ ht h => ?_⟩
    exact (funded _ _ (mem ht)).eval (fun i => by simpa [val,pt])

open _root_.Filter

public theorem closure [TiltLaw] [FundingAPI] [VerticalAPI] : RFAPI where
  limit d P x X := by
    have t := tilt d P x
    have s := bench d P
    have eq : P.val.fare ((tests ℚ (one d) _ (pt x)).obj X) =
        (chart d P).fare (pt (-↑x)) X := TiltLaw.fare s t X
    rw [eq]
    exact (s.tendsto_fare t.mem X).comp
      ((show Continuous (pt (G := ℂ)) by unfold pt; fun_prop).continuousAt.continuousWithinAt
        |>.tendsto_nhdsWithin (fun _ h _ => h))

end RFProof
end OAI.NumberTheory.Langlands.Probe
