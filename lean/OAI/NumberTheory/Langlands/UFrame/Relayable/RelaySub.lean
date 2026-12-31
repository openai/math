module

public import OAI.NumberTheory.Langlands.UFrame.Down
public import OAI.NumberTheory.Langlands.ULPlan.Sub
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.ULPlan.SubPart
import OAI.NumberTheory.Langlands.AFBasic

/-!
## Relay arrows carry ultraproduct subobjects
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace UFrame.Relayable

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {D : I → Ac.{0}} [∀ i, Abel (D i)] [∀ i, Measured (D i)]
  {F : ∀ i, AF (C i) (D i)} {r : ℝ} (h : U.Relayable F r)
  [Serre.Available.{0}]

local notation "P" => U.ranked C
local notation "Q" => U.ranked D

lemma relay_sub (X : (P).cat) (s : ∀ i, Sb (X.rep i)) :
    h.relay.sub ((P).sub X s) =
      (Q).sub (h.relay X) (fun i => (F i).sub (s i)) := by
  rw [← (P).range_incl, h.scales.exact.sub_range, ULPlan.incl, h.map, ← (Q).sub_range]
  rfl

lemma down_sub
    (X : ∀ i, D i) (Y : ∀ i, C i) (q : ∀ i, Mor (X i) (F i (Y i)))
    (t : ∀ i, Sb (X i)) (s : ∀ i, Sb (Y i))
    {t' : Sb ((Q).totalObj X)} {s' : Sb ((P).totalObj Y)}
    (ht : ∀ x, ((Q).totalIso X x).hom.push t' = (Q).sub _ t)
    (hs : ∀ y, s' = ((P).totalIso Y y).hom.pull ((P).sub _ s))
    (k : ∀ᶠ i in U.f, (q i).push (t i) ≤ (F i).sub (s i)) :
    (h.down X Y q).push t' ≤ h.relay.sub s' := by
  by_cases ok : (Q).ok X ∧ (P).ok Y
  · rw [down, dite_eq_left ok, Mor.seq_push, Mor.seq_push, ht,
      hs ok.2, IsoA.pull_eq_push, h.scales.exact.sub_push, h.relay_sub,
      ← (Q).sub_push]
    exact Mor.push_mono _ ((Q).sub_mono_ae _ k)
  · rw [down,dite_eq_right ok,Mor.zero_push]
    exact bot_le

end UFrame.Relayable
end OAI.NumberTheory.Langlands
