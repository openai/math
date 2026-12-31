module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.Table
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.StrikeLift

/-!
# Transmit a strike to a record and call the capacity assertion

Given one-axis limsup quote, get the bound on actual returned pulses.
At a fixed record, all sectors return the same number of pulses,
because Both records the bit at each axis (regardless of matching).
Take the returns from each sector; their lifts combine through the
Record incidence sum, from the same pre-slot Burst acting on every
sector. Their sum is exactly the `surround` in the CapLimit clause.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule

open CategoryTheory.Langlands

open scoped Ac
open Recording Filter

variable {τ : Type} {N C : Ac.{0}} [Tensor N] [Tensor C]
variable {J : Type} [Fintype J]
variable {σ : Type} [Fintype σ]
variable (u : Capsule τ N) (f : TFun N C) (X : σ → C) (p : σ → Equiv.Perm J)

private lemma wrap {S T Y U V : C} {d n : ℕ} {pre : Burst τ T d} {w : Burst τ Y n}
    {i : Mor S T} {r : Mor S Y} (h : pre.Lifts w i r) (g : Mor U V) :
    (pre.map (tLeft V)).Lifts (w.map (tLeft U)) (g ⊗ₐ i) (U ◁ₐ r) := by
  rw [← wl_seq_wr]
  refine (h.map (tLeft U)).along _ (fun k t => ?_)
  exact (wl_seq_wr g (pre.pulse k t)).trans (wr_seq_wl ..).symm

private lemma surrounds {d n : ℕ} (z : Both J)
    (pre : Burst τ (u.space f J).slot d)
    (w : ∀ a, Burst τ (u.stock p z a) n)
    (h : ∀ a : Bin p z, pre.Lifts (folded f a.1.2 (w a))
      (u.tailInc f (p a.1.1) a.1.2) (u.tailRead f a.1.2)) :
    (pre.map (tLeft (bipro X))).Lifts
      (surround f.toAF (rootsIn X p z) (u.folds f p z) w)
      ((u.table f X p).inc z) ((u.table f X p).read z) := by
  apply Burst.lifts_sum
  exact fun a => wrap (h a) (bipro.incl X a.1.1)

variable {u f X p}
  [Abel C] [Measured C] [LengthComplete C] [TensorExact C]
  [Abel N] [Measured N] [TensorExact N] [DecidableEq J]
  {sg : Signs τ N}

lemma relay (hu : u.Good sg) (hsg : Signs.Closed sg) (hf : f.toAF.Exact)
    {z : Both J} {U : Sb (bipro X)} {j : J ⊕ J} {β : EReal} {t : ℝ}
    (hq : u.Quote f X p z U j β) (ht : β < t) :
    ∀ᶠ d in atTop, ∀ s : Strike u J d, s.Prepared j →
      ∃ b : Burst τ ((u.table f X p).obj z) (width d (bit z j)),
        ((s.seed f).map (tLeft (bipro X))).Lifts b
          ((u.table f X p).inc z) ((u.table f X p).read z) ∧
        b.cap (u.cut f X p z U) ≤ d * rk (u.cut f X p z U) + t := by
  filter_upwards [hq.eventually t ht] with d hd s hs
  choose w hr he hl using fun a : Bin p z =>
    hs.one_sector f hu hsg (p a.1.1) a.1.2 (congrArg (width d) (bit_eq a j))
  refine ⟨_, surrounds u f X p z (s.seed f) w hl, hd _ w he ?_⟩
  exact Burst.reliable_sum fun a =>
    (((hr a).map hf).pull (u.folds f p z a)).map (tLeft_exact _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule
