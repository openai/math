module

public import OAI.CategoryTheory.Langlands.SeqRep.Thread.SeqAction
public import OAI.NumberTheory.Langlands.UFrame.ScaleMap

public section

namespace OAI.NumberTheory.Langlands.UFrame.ScaleMap

open Filter

variable {J Ω : Type} [Serre.Available.{0}] {U : UFrame J} {k : J → ℝ} {hk : ∀ i, 0 < k i}
  {C D : J → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [∀ i, Abel (D i)] [∀ i, Measured (D i)]
  {f : ∀ i, AF (C i) (D i)} (m : U.ScaleMap k hk f)

theorem prices (a : ∀ i, Panel.Action Ω (f i)) {L : Panel.Law Ω}
    (ha : ∀ i, (a i).Prices L) :
    (m.thread.action a).Prices L := by
  intro w r hr X
  refine tendsto_nhds_unique
    (U.rankScale_arrow k hk (m.thread.eval_arrow (a := a) .rep w)) ?_
  refine ((U.rankScale_len k hk C X).mul_const r).congr ?_
  intro i
  rw [mul_assoc, ha i hr]
  rfl

end OAI.NumberTheory.Langlands.UFrame.ScaleMap
