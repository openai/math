module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.Transfer
public import OAI.NumberTheory.Transcendence.Curves.Paths.Monodromy
public import OAI.NumberTheory.Transcendence.Curves.Localization.Geometry
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs

/-!
# Coordinate charts from transfer kernels

Coordinates for fibers in terms of slots in a fixed fiber. We also
give a rescaled transfer estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Matrix MatrixApprox Kernel Filter Arith
open Real (log exp)

variable {k : Type} [Field k] {L : Line k} {A : Cover L}

namespace Transfer

variable (T : A.Transfer)

section
variable {ι : k →+* ℂ} {S : Type} [Fintype S]

def chart {w : U (L.poles ι)} (e : S ≃ A.Fiber ι w) (x : U (L.poles ι)) :
    Coord S (A.Fiber ι x) ℂ where
  mat := Matrix.of fun s p => T.K true p.val (e s).val
  inv := Matrix.of fun p s => T.K false p.val (e s).val
  mat_inv := by
    intro d
    ext i j
    rw [one_apply, mul_apply]
    simpa using T.sum_sheet true (L.eval_isUnit_coe ι x).ne_zero (e i) (e j)
  inv_mat := by
    intro d
    ext i j
    rw [one_apply, mul_apply, ← Equiv.sum_comp e.symm]
    by_cases h : i = j <;> simpa [h] using T.sum_slot false (L.eval_isUnit_coe ι w).ne_zero i j

lemma analytic_K_direct (b) (x : U (L.poles ι)) (p : A.Fiber ι x) (q : A.Pt ι) :
    AnalyticAt ℂ (fun z => T.K b (A.directSection x p z) q) (x : ℂ) :=
  T.analyticAt_K (A.analytic_directSection p (by simp)) b q

lemma taylor_K_direct (b) (x : U (L.poles ι)) (p : A.Fiber ι x) (q : A.Pt ι) :
    taylorSeries x (fun z => T.K b (A.directSection x p z) q) = T.series b p.val q := by
  rw [T.taylorSeries_K _ (A.analytic_directSection p (by simp))]
  · rw [directSection_coe, direct_refl, monodromy_refl]; rfl
  · filter_upwards [(isOpen_U _).eventually_mem x.property] with z hz
    exact A.z_directSection p hz

end

/-- Transfer estimates in terms of the external scale n. -/
structure Bound (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (n : ℕ) (C H : ℝ) : Prop where
  height (m : ℕ) : affineHeight (T.coeffs ρ a Z m) ≤ H + C * m * log n
  core {ι : k →+* ℂ} {x : U (L.poles ι)} (b)
    (p : A.Fiber ι x) (q : A.Fiber ι (ι a)) {r : ℝ}
    (hr : 0 ≤ r) (hx : InCore (exp r) x) :
    ‖T.K b p.val q.val‖ ≤ exp (H + C * r)

lemma Bound.chart_small {ρ a Z n C H} {T : A.Transfer} (h : T.Bound ρ a Z n C H)
    {ι : k →+* ℂ} {S : Type} [Fintype S] {w : U (L.poles ι)} (hw : (w : ℂ) = ι a)
    (e : S ≃ A.Fiber ι w) {x : U (L.poles ι)} {r : ℝ}
    (hr : 0 ≤ r) (hx : InCore (exp r) x) :
    (T.chart e x).Small (H + C * r) :=
  let q (s) : A.Fiber ι (ι a) := ⟨(e s).val, (e s).property.trans hw⟩
  ⟨fun s p => h.core true p (q s) hr hx, fun p s => h.core false p (q s) hr hx⟩

end Transfer

lemma HasTransfer.eventually_bound [NumberField k] {Q : Prop} (h : HasTransfer Q)
    (L : Line k) (ρ : k →+* qbar) (a : k) (ha : L.d.eval a ≠ 0)
    (Z : Finset qbar) (d : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {A B : Cover L}, A.SplitBy B → B.Regular → A.deg + B.deg + 2 ≤ n^d →
        ∃ (T : A.Transfer) (H : ℝ), 1 ≤ H ∧ (Q → H ≤ (n : ℝ)^C) ∧ T.Bound ρ a Z n C H := by
  obtain ⟨c, _, h'⟩ := h L ρ a ha Z
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (d * c)]
    with C hc hd n hn A B hs hr hg
  obtain ⟨H,hH,hQ,T,ht⟩ := h' hs hr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg' : (A.deg : ℝ) + B.deg + 2 ≤ (n : ℝ)^d := by exact_mod_cast hg
  refine ⟨T, H, hH, fun q => (hQ q).trans ?_, ⟨fun m => (ht.height m).trans ?_, ?_⟩⟩
  · refine le_trans ?_ (pow_le_pow_right₀ hn' hd)
    rw [pow_mul]; gcongr
  · apply add_le_add le_rfl
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hg')
      (by positivity)) ?_
    rw [Real.log_pow, ← mul_assoc, mul_comm _ (d:ℝ), ← mul_assoc]
    have := Real.log_nonneg hn'
    gcongr
    exact_mod_cast hd
  · intro ι x b p q r hr hx
    refine (ht.arch _ _ _ q hr ?_ ?_).trans ?_
    · rw [p.property]; exact hx.norm_le
    · intro z hz
      rw [p.property, ← dist_eq_norm, Real.exp_neg, ← one_div]
      exact hx.le_dist hz
    · gcongr

end OAI.NumberTheory.Transcendence.Curves.Cover
