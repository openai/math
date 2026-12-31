module

public import OAI.NumberTheory.Langlands.UFrame.Branch
public import Mathlib.Basic.Real.Basic

/-! # Width going to infinity after each year -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame.Branch
open Filter

variable {I J L : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame L}

/-- Tending to infinity after each year (up to exceptions). -/
def Far (b : U.Branch V) (W : J → ℝ) : Prop :=
  ∀ᶠ i in U.f, Tendsto W (b.over i).f atTop

namespace Far

variable {b : U.Branch V} {W : J → ℝ}

lemma lim (h : b.Far W) : Tendsto W V.f atTop := b.limits h

lemma pre (h : b.Far W) (c : Z.Branch U) : (c.trans b).Far W := by
  filter_upwards [c.eventually_iff.mp h] with l hl
  intro S hS
  exact (c.eventually_trans_iff b).mpr (hl.mono fun _ hi => hi hS)

lemma post (h : b.Far W) (c : V.Branch Z) : (b.trans c).Far (W ∘ c.base) :=
  h.mono fun _ hi => hi.comp (c.tendsto_after _)

lemma bridge (h : b.Far W)
    {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'} {b' : U'.Branch V'}
    {f : I' → I} {g : J' → J} (e : b.Bridges b' f g)
    (hf : Tendsto f U'.f U.f) : b'.Far (W ∘ g) :=
  (hf.eventually h).mono fun i hi => hi.comp (e.traces i)

end Far
end OAI.NumberTheory.Langlands.UFrame.Branch
