module

public import OAI.Yamabe.TorusCap.BoundaryFieldSliceCalculus
public import OAI.Yamabe.Sobolev.BlockMultipliers
public import OAI.Yamabe.Sobolev.EvalDefs
import OAI.Yamabe.Sobolev.Eval

namespace OAI

/-!
Paired Hartley coefficients on the boundary three-torus. With this pairing,
the slice derivatives are Fourier multipliers: they act on the k-th pair by
`CoefficientPair.J` times the angular frequency.
-/

public section
noncomputable section

namespace Yamabe.TorusCap
open Manifolds Sobolev MeasureTheory
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Tor3 → E}

/-- Hartley coefficients at modes k and -k. -/
@[expose] def cfPair (f : Tor3 → E) (k : Fin 3 → ℤ) : CoefficientPair E :=
  CoefficientPair.mk (hartleyCoefficient f k) (hartleyCoefficient f (-k))

@[simp] theorem cfPair_fst (f : Tor3 → E) (k) : (cfPair f k).fst = hartleyCoefficient f k := rfl

@[simp] theorem cfPair_snd (f : Tor3 → E) (k) : (cfPair f k).snd = hartleyCoefficient f (-k) := rfl

theorem cfPair_neg_freq (f : Tor3 → E) (k) :
    cfPair f (-k) = CoefficientPair.swap (cfPair f k) := by
  apply CoefficientPair.ext <;> simp

@[simp] theorem cfPair_zero (k) : cfPair (0 : Tor3 → E) k = 0 := by
  apply CoefficientPair.ext <;> simp

theorem cfPair_add (hf : Continuous f) (hg : Continuous g) (k) :
    cfPair (f + g) k = cfPair f k + cfPair g k := by
  apply CoefficientPair.ext <;> simp [hartleyCoefficient_add hf hg]

theorem cfPair_neg (f : Tor3 → E) (k) :
    cfPair (-f) k = -cfPair f k := by
  apply CoefficientPair.ext <;> simp [hartleyCoefficient_neg]

theorem cfPair_sub (hf : Continuous f) (hg : Continuous g) (k) :
    cfPair (f - g) k = cfPair f k - cfPair g k := by
  apply CoefficientPair.ext <;> simp [hartleyCoefficient_sub hf hg]

theorem cfPair_smul (r : ℝ) (f : Tor3 → E) (k) :
    cfPair (r • f) k = r • cfPair f k := by
  apply CoefficientPair.ext <;> simp [hartleyCoefficient_smul]

theorem cfPair_sum {κ : Type*} {s : Finset κ} {f : κ → Tor3 → E}
    (h : ∀ i ∈ s, Continuous (f i)) (k) :
    cfPair (∑ i ∈ s, f i) k = ∑ i ∈ s, cfPair (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self ..)
    have hs := fun j hj => h j (Finset.mem_insert_of_mem (b := i) hj)
    have hc : Continuous (∑ x ∈ s, f x) := by
      rw [show (∑ x ∈ s, f x) = fun y => ∑ x ∈ s, f x y from funext fun _ =>
        Finset.sum_apply ..]
      exact continuous_finsetSum _ hs
    rw [Finset.sum_insert hi, Finset.sum_insert hi, cfPair_add hi' hc, ih hs]

theorem cfPair_clm [CompleteSpace E] [CompleteSpace F] (hf : Continuous f)
    (L : E →L[ℝ] F) (k) :
    cfPair (fun y => L (f y)) k = CoefficientPair.map L (cfPair f k) := by
  apply CoefficientPair.ext <;> simp [hartleyCoefficient_clm hf]

theorem cfPair_sliceDerivative (hf : Smooth 1 f) (i k) :
    cfPair (sliceDerivative i f) k = Boundary.freq k (Hexagonal.e i) • CoefficientPair.J (cfPair f k) := by
  apply CoefficientPair.ext <;> simp [cf_sliceDerivative hf]

theorem cfPair_ext [FiniteDimensional ℝ E] (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k, cfPair f k = cfPair g k) : f = g :=
  hartleyCoefficient_ext hf hg (funext fun k => congrArg (·.fst) (h k))

theorem cfPair_eval [FiniteDimensional ℝ E] {s : ℝ} (hs : 3 / 2 < s)
    (u : Modes (Fin 3) E s) (k) :
    cfPair u.eval k = Modes.block k u := by
  unfold cfPair
  rw [u.hartleyCoefficient_eval (by simpa using hs)]
  apply CoefficientPair.ext <;> simp

/-- Parseval in paired modes. -/
theorem hasSum_cfPair_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f g : Tor3 → V} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun k => ⟪cfPair f k, cfPair g k⟫_ℝ / 2) (∫ y, ⟪f y, g y⟫_ℝ) := by
  have h : HasSum (fun k => ⟪hartleyCoefficient f k, hartleyCoefficient g k⟫_ℝ) (∫ y, ⟪f y, g y⟫_ℝ) :=
    parseval_bilinear (innerSL ℝ) hf hg
  have h' := (h.add ((Equiv.neg _).hasSum_iff.2 h)).div_const 2
  rw [add_self_div_two] at h'
  exact h'

end Yamabe.TorusCap

end

end

end OAI
