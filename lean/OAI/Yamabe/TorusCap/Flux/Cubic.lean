module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Tactic.GCongr
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

/-!
# Elementary transmission estimate on cubic remainders

For a real trilinear form T, compare the cubic T(w,w,w) evaluated at two functions
w = s + d and w' = s' + d'. The s variables will represent soft modes, d hard modes.
Assume d = p + h n and d' = h p + n, h in [0,1], and s' - s is controlled by 1-h too.
After subtracting the soft and linear terms, remainders are cubic with at least two hard
factors each. Their difference is bounded by a small coefficient times
(1-h)(|p|²+|n|²), provided s,s',w,w' are pointwise small (not p,n individually).

The final lemma `transmission_integral_le` integrates this estimate, assuming the linear
term integrates to 0 (orthogonality condition), and soft cubic inequality.
Thus cubic errors are controlled by a small multiple of (1-h) times squared L² norms of
p,n, suitable for absorption into quadratic energy differences.
-/

public section

noncomputable section

namespace Yamabe.TorusCap.Flux.SpectralBounds

open scoped RealInnerProductSpace Yamabe.NormedInstances

section Cubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)

/-- Term linear in the perturbation. -/
def lin (s d : E) : ℝ := T s s d + T s d s + T d s s

/-- Remainder at least quadratic in the perturbation. -/
def rem (s d : E) : ℝ :=
  T s d d + T d s d + T d d s + T d d d

theorem cubic_expand (s d : E) :
    T (s + d) (s + d) (s + d) = T s s s + lin T s d + rem T s d := by
  simp only [map_add, add_apply, lin, rem]
  ring

private theorem t_le {x y z : E} {a b c : ℝ}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hz : ‖z‖ ≤ c) :
    T x y z ≤ ‖T‖ * a * b * c := by
  have : 0 ≤ a := (norm_nonneg _).trans hx
  have : 0 ≤ b := (norm_nonneg _).trans hy
  have : 0 ≤ c := (norm_nonneg _).trans hz
  apply (le_abs_self _).trans
  apply ((T x y).le_of_opNorm_le (T.le_opNorm₂ x y) z).trans
  gcongr

private theorem telescope (x y z x' y' z' : E) :
    T x y z - T x' y' z' =
      T (x - x') y z + T x' (y - y') z + T x' y' (z - z') := by
  simp only [map_sub, sub_apply]
  ring

private theorem rem_sub_le {s d s' d' : E} {δ k P : ℝ}
    (hs : ‖s‖ ≤ δ) (hs' : ‖s'‖ ≤ δ)
    (hd : ‖d‖ ≤ P) (hd' : ‖d'‖ ≤ P)
    (he : ‖d‖ ≤ 2 * δ) (he' : ‖d'‖ ≤ 2 * δ)
    (hss : ‖s - s'‖ ≤ 3 * δ * k) (hdd : ‖d - d'‖ ≤ k * P) :
    rem T s d - rem T s' d' ≤ 21 * ‖T‖ * δ * k * P ^ 2 := by
  unfold rem
  rw [add_sub_add_comm, add_sub_add_comm _ (T d d s), add_sub_add_comm _ (T d s d)]
  rw [telescope, telescope, telescope, telescope]
  apply le_trans (add_le_add (add_le_add (add_le_add
      (add_le_add (add_le_add (t_le T hss hd hd) (t_le T hs' hdd hd)) (t_le T hs' hd' hdd))
      (add_le_add (add_le_add (t_le T hdd hs hd) (t_le T hd' hss hd)) (t_le T hd' hs' hdd)))
      (add_le_add (add_le_add (t_le T hdd hd hs) (t_le T hd' hdd hs)) (t_le T hd' hd' hss)))
      (add_le_add (add_le_add (t_le T hdd he hd) (t_le T hd' hdd he)) (t_le T he' hd' hdd)))
  exact le_of_eq (by ring)

/-- Difference of cubic remainders in transmission form.
    Note that smallness of d,d' is required, but not of p,n individually. -/
theorem transmission_rem_le {s d s' d' p n : E} {δ h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hd : d = p + h • n) (hd' : d' = h • p + n)
    (hs : ‖s‖ ≤ δ) (hs' : ‖s'‖ ≤ δ)
    (hw : ‖s + d‖ ≤ δ) (hw' : ‖s' + d'‖ ≤ δ)
    (hss : ‖s' - s‖ ≤ 3 * δ * (1 - h)) :
    rem T s' d' - rem T s d ≤ 42 * ‖T‖ * δ * (1 - h) * (‖p‖ ^ 2 + ‖n‖ ^ 2) := by
  have small (x y : E) (hx : ‖x‖ ≤ δ) (hy : ‖x + y‖ ≤ δ) : ‖y‖ ≤ 2 * δ := by
    simpa [two_mul] using (norm_sub_le (x + y) x).trans (add_le_add hy hx)
  have hk := sub_nonneg.mpr h1
  have hm (u : E) : ‖h • u‖ ≤ ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have e₁ : ‖d‖ ≤ ‖p‖ + ‖n‖ := by
    rw [hd]; exact (norm_add_le ..).trans (add_le_add le_rfl (hm _))
  have e₂ : ‖d'‖ ≤ ‖p‖ + ‖n‖ := by
    rw [hd']; exact (norm_add_le ..).trans (add_le_add (hm _) le_rfl)
  have e₃ : ‖d' - d‖ ≤ (1 - h) * (‖p‖ + ‖n‖) := by
    rw [norm_sub_rev, show d - d' = (1 - h) • (p - n) by
      rw [hd, hd', smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (norm_sub_le ..) hk
  apply (rem_sub_le T hs' hs e₂ e₁ (small _ _ hs' hw') (small _ _ hs hw) hss e₃).trans
  have e₄ : (‖p‖ + ‖n‖) ^ 2 ≤ 2 * (‖p‖ ^ 2 + ‖n‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖p‖ - ‖n‖)]
  have : 0 ≤ δ := (norm_nonneg _).trans hs
  apply le_trans (mul_le_mul_of_nonneg_left e₄ (by positivity))
  exact le_of_eq (by ring)

section Gradient

variable [CompleteSpace E]

/-- Riesz representative of the linear term. -/
def grad (s : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    (T s s + (T s).flip s + (T.flip s).flip s)

theorem inner_grad (s d : E) : ⟪grad T s, d⟫ = lin T s d := by
  rw [grad, InnerProductSpace.toDual_symm_apply]
  rfl

theorem grad_equivariant {g : E → E} (hg : Function.Surjective g)
    (hi : ∀ x y, ⟪g x, g y⟫ = ⟪x, y⟫)
    (hT : ∀ x y z, T (g x) (g y) (g z) = T x y z)
    (s : E) : grad T (g s) = g (grad T s) := by
  refine ext_inner_right ℝ fun v => ?_
  obtain ⟨d, rfl⟩ := hg v
  simp only [hi, inner_grad, lin, hT]

end Gradient

end Cubic

section Integral

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- Transmission estimate after integration. -/
theorem transmission_integral_le {s s' p n d d' w w' : X → E}
    (cs : Continuous s) (cs' : Continuous s') (cp : Continuous p) (cn : Continuous n)
    {δ h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (ed : ∀ x, d x = p x + h • n x) (ed' : ∀ x, d' x = h • p x + n x)
    (ew : ∀ x, w x = s x + d x) (ew' : ∀ x, w' x = s' x + d' x)
    (hs : ∀ x, ‖s x‖ ≤ δ) (hs' : ∀ x, ‖s' x‖ ≤ δ)
    (hw : ∀ x, ‖w x‖ ≤ δ) (hw' : ∀ x, ‖w' x‖ ≤ δ)
    (hss : ∀ x, ‖s' x - s x‖ ≤ 3 * δ * (1 - h))
    (hsoft : ∀ x, T (s' x) (s' x) (s' x) ≤ T (s x) (s x) (s x))
    (ho : (∫ x, ⟪grad T (s x), d x⟫ ∂μ) = 0)
    (ho' : (∫ x, ⟪grad T (s' x), d' x⟫ ∂μ) = 0) :
    (∫ x, T (w' x) (w' x) (w' x) ∂μ) - (∫ x, T (w x) (w x) (w x) ∂μ) ≤
      42 * ‖T‖ * δ * (1 - h) * ((∫ x, ‖p x‖ ^ 2 ∂μ) + ∫ x, ‖n x‖ ^ 2 ∂μ) := by
  have cd : Continuous d := by rw [funext ed]; fun_prop
  have cd' : Continuous d' := by rw [funext ed']; fun_prop
  have cw : Continuous w := by rw [funext ew]; fun_prop
  have cw' : Continuous w' := by rw [funext ew']; fun_prop
  have it {v : X → E} (hv : Continuous v) :
      Integrable (fun x => T (v x) (v x) (v x)) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  have il {u v : X → E} (hu : Continuous u) (hv : Continuous v) :
      Integrable (fun x => lin T (u x) (v x)) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold lin
    fun_prop
  have iq {v : X → E} (hv : Continuous v) :
      Integrable (fun x => ‖v x‖ ^ 2) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  simp only [inner_grad] at ho ho'
  nth_rw 1 [← sub_zero (∫ x, T (w' x) (w' x) (w' x) ∂μ), ← ho']
  nth_rw 1 [← sub_zero (∫ x, T (w x) (w x) (w x) ∂μ), ← ho]
  rw [← integral_sub (it cw') (il cs' cd'), ← integral_sub (it cw) (il cs cd)]
  rw [← integral_sub ((it cw').sub' (il cs' cd')) ((it cw).sub' (il cs cd))]
  rw [← integral_add (iq cp) (iq cn), ← integral_const_mul]
  refine integral_mono (((it cw').sub' (il cs' cd')).sub' ((it cw).sub' (il cs cd)))
    (((iq cp).fun_add (iq cn)).const_mul _) ?_
  intro x
  simp only [ew x, ew' x, cubic_expand]
  have hx := transmission_rem_le T h0 h1 (ed x) (ed' x) (hs x) (hs' x)
    (ew x ▸ hw x) (ew' x ▸ hw' x) (hss x)
  linarith only [hx, hsoft x]

end Integral

end Yamabe.TorusCap.Flux.SpectralBounds

end

end

end OAI
