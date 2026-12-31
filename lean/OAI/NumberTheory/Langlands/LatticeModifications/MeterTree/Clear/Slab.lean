module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Geo
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Slab

/-! # Integrating the geometric bill with clocks -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open Rates Digit Real FieldSetup

theorem Clear.bill [GeoAPI] {T : MeterTree} {p : Nat.Primes} {ι : Type}
    [Fintype ι] [DecidableEq ι] {σ : Type*} [Fintype σ]
    {D L : ℕ} {v : T.Row → Sheet p ι} {a : T.Pool → ℚ}
    {Z : ℝ} {g : T.Dial} {R : Reserve} {w : σ → Slab}
    (hc : Clear Z v a) (hg : Allowed Z g R L)
    (hw : Slab.Cover p w) (j : ℝ) (F : σ → T.Tariff)
    (hf : ∀ u ∈ slit p, ∀ i m, (w i).Hit p m (u+j) → Fires D L v a g R u m (F i)) :
    Sheet.bill v ((T.loom p a).top L).mat (mask L (temp g)) =
      ∑ i, ((w i).length * score g L (F i)
        + exp (-j) * (w i).mass * cost (p.val^D : ℝ) L (F i)) := by
  refine (hw.totals j (fun i => score g L (F i))
    (fun i => cost (p.val^D : ℝ) L (F i)) ?_).eq
  intro u hu i m hi
  rw [GeoAPI.fee hc hg hu (hf u hu i m hi), exp_add, mul_comm _ (logP p),
    exp_mul, exp_logP, rpow_intCast]

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
