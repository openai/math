module

import OAI.NumberTheory.Langlands.Newton
public import OAI.NumberTheory.Langlands.LFuncBasic
public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Reading atoms: the formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

open Analysis.Langlands Extensions

open Complex Filter Topology

/-- Smooth pulse at `a`, radius `r>0`. -/
def pulse (a r : ℝ) (x : ℝ) : ℂ :=
  if h : 0 < r then ↑((⟨r/2,r, by linarith, by linarith⟩ : ContDiffBump a) x) else 0

/-- Negative normalized trace at the pulse. -/
def negative (m : ℝ → ℕ) (a r : ℝ) : ℂ :=
  -∑' t, (m t : ℂ) * angFT (pulse a r) t

variable {F : Type} [Field F] [NumberField F] (v : FinPlace F) (m n : ℝ → ℕ)

/-- Reconstructed by all positive power sums. -/
structure Readout (l : Multiset ℂ) : Prop where
  nonzero : 0 ∉ l
  powers (k : ℕ+) :
    Tendsto (fun r => negative m (primeTimeK (v,k)) r - negative n (primeTimeK (v,k)) r)
      (𝓝[>] 0) (𝓝 (primeWeightK (v,k) * (l.map (· ^ (k : ℕ))).sum))

/-- Decode the Satake multiset at `v` from untwisted multiplicities `m` and
sign-twisted multiplicities `n`. -/
def decode : Multiset ℂ :=
  Classical.epsilon (Readout v m n)

variable {v m n} {l l' : Multiset ℂ}

private lemma Readout.esymm (h : Readout v m n l) (h' : Readout v m n l') (i : ℕ) :
    l.esymm i = l'.esymm i := by
  apply Multiset.esymm_eq_of_powerSum_eq_of_regular
  · intro j hj _
    exact mul_right_injective₀ (Nat.cast_ne_zero.mpr hj.ne')
  · intro j hj _
    let k : ℕ+ := ⟨j,hj⟩
    have hw : (primeWeightK (v,k) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (mul_pos v.logNorm_pos (Real.exp_pos _)).ne'
    exact mul_left_cancel₀ hw (tendsto_nhds_unique (h.powers k) (h'.powers k))

private lemma Readout.card_le (h : Readout v m n l) (h' : Readout v m n l') :
    l.card ≤ l'.card := by
  by_contra! hc
  have e := h.esymm h' l.card
  rw [Multiset.esymm_card, Multiset.esymm_of_card_lt _ hc] at e
  exact h.nonzero (Multiset.prod_eq_zero_iff.mp e)

lemma Readout.unique (h : Readout v m n l) (h' : Readout v m n l') : l = l' :=
  Multiset.eq_of_esymm_eq _ _ ((h.card_le h').antisymm (h'.card_le h))
    fun i _ _ => h.esymm h' i

lemma Readout.decode_eq (h : Readout v m n l) : decode v m n = l :=
  h.unique (Classical.epsilon_spec ⟨_, h⟩) |>.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading
