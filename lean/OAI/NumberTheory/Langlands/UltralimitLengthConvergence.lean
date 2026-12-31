module

public import OAI.NumberTheory.Langlands.ULPlan.Sub
import OAI.NumberTheory.Langlands.Length.ELengthPrecomp

/-!
# Convergence of lengths in a measured ultralimit

Given `P.Transfers k L`, i.e. convergence of lengths of objects, we get convergence
of lengths of subobjects, ranks of arrows, and pseudodistances.

* `P.transfers` for the plan weights, extended length in the limit.
* `U.ranked_transfers` for measured categories, real lengths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)
variable [Serre.Available.{max u v}]

section

variable {G : Type*} [AddCommMonoid G] [PartialOrder G] [TopologicalSpace G]

def Transfers (k : ∀ i, Length (C i) G) (L : Length P.cat G) : Prop :=
  ∀ X : P.cat, Tendsto (fun i => k i (X.rep i)) U.f (𝓝 (L X))

variable {P} {k : ∀ i, Length (C i) G} {L : Length P.cat G}

theorem Transfers.sb (h : P.Transfers k L) (X : P.cat) (s : ∀ i, Sb (X.rep i)) :
    Tendsto (fun i => (k i).sb (s i)) U.f (𝓝 (L.sb (P.sub X s))) := by
  let S := P.rawSub X s
  have h' : Tendsto (fun i => ((k i).precomp (P.eval_exact i)).sb S)
      U.f (𝓝 ((L.precomp P.q_exact).sb S)) :=
    h (P.q S.obj)
  simpa only [Length.precomp_sb, S, eval_rawSub] using! h'

theorem Transfers.rk (h : P.Transfers k L) (X Y : P.cat)
    (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    Tendsto (fun i => (k i).rk (f i)) U.f (𝓝 (L.rk (P.map X Y f))) := by
  rw [Length.rk, ← P.sub_range]
  exact h.sb _ _

end

theorem transfers : P.Transfers P.weight (elen P.cat) := P.tendsto_elen

section

variable {P} {k : ∀ i, Length (C i) ℝ≥0∞} {L : Length P.cat ℝ≥0∞}

theorem Transfers.eGap (h : P.Transfers k L) (X : P.cat) (s t : ∀ i, Sb (X.rep i)) :
    Tendsto (fun i => (k i).eGap (s i) (t i)) U.f
      (𝓝 (L.eGap (P.sub X s) (P.sub X t))) := by
  let S := P.rawSub X s
  let T := P.rawSub X t
  have h' : Tendsto (fun i => ((k i).precomp (P.eval_exact i)).eGap S T)
      U.f (𝓝 ((L.precomp P.q_exact).eGap S T)) :=
    h (P.q (S.incl ≫ₐ T.proj).range.obj)
  simpa only [Length.precomp_eGap, S, T, eval_rawSub] using! h'

theorem Transfers.sbEDist (h : P.Transfers k L) (X : P.cat) (s t : ∀ i, Sb (X.rep i)) :
    Tendsto (fun i => (k i).sbEDist (s i) (t i)) U.f
      (𝓝 (L.sbEDist (P.sub X s) (P.sub X t))) :=
  (h.eGap X s t).add (h.eGap X t s)

end

section

variable {P} {k : ∀ i, Length (C i) ℝ} {L : Length P.cat ℝ}

theorem Transfers.sbDist (h : P.Transfers k L) (X : P.cat) (s t : ∀ i, Sb (X.rep i)) :
    Tendsto (fun i => (k i).sbDist (s i) (t i)) U.f
      (𝓝 (L.sbDist (P.sub X s) (P.sub X t))) := by
  rw [Length.sbDist, ← sub_sup, ← sub_inf]
  exact (h.sb X _).sub (h.sb X _)

theorem transfers_en_iff :
    P.Transfers (fun i => (k i).en) L.en ↔ P.Transfers k L := by
  constructor
  · intro h X
    have c : ContinuousAt ENNReal.toReal (ENNReal.ofReal (L X)) :=
      ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top
    have hX : Tendsto (fun i => ENNReal.ofReal (k i (X.rep i))) U.f
        (𝓝 (ENNReal.ofReal (L X))) := h X
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (Length.nonneg _ _)] using
      c.tendsto.comp hX
  · intro h X
    exact (ENNReal.continuous_ofReal.tendsto _).comp (h X)

end

theorem transfers_real [P.FiniteMass] (k : ∀ i, Length (C i) ℝ)
    (h : ∀ i, (k i).en = P.weight i) :
    P.Transfers k (len P.cat) := by
  rw [← transfers_en_iff, funext h, en_len]
  exact P.transfers

variable (U C) [∀ i, Measured (C i)]

theorem _root_.OAI.NumberTheory.Langlands.UFrame.ranked_transfers :
    (U.ranked C).Transfers (fun i => len (C i)) (len (U.ranked C).cat) :=
  (U.ranked C).transfers_real _ fun _ => rfl

end OAI.NumberTheory.Langlands.ULPlan
