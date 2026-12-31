module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step.StepAmp
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Mount
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# Entries at a step

In a step with amplification at internal positions, active arrows
on a bank can be given by:

1. a passive step morphism on an internal battery in that bank
   (by the amplifier dictionary: `supports_bank_iff`);
2. the same, even requiring **component representatives** of
   that morphism (at the expense of more battery positions);
3. component representatives of the active arrows, obtained
   using the component batteries.

Also the prescription of 1 can be interpreted componentwise,
using representatives of the **graph** (as predicate; not
necessarily graphs themselves).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {H : I → Ac.{0}}
  [∀ i, Abel (H i)] [∀ i, Tensor (H i)] [∀ i, Measured (H i)]
  [∀ i, TensorMeasured (H i)] [Serre.Available.{0}]

local notation "P" => U.ranked H

variable {S : I → Store.{0}} {B : ∀ i, ChartBook (S i)}
  {K : ∀ i, PackOn (B i) (H i)}
  (V : ∀ i, Amplified (K i)) [∀ i, (V i).w.Sound]
  (R : Stock.Step U (fun i => (V i).w) (fun i => (V i).scales))

local notation "Q" => U.ranked fun i => Stock.C (Packed.w (Amplified.toPacked (V i)))
local notation "G" => R.stock.F
local notation "L" => pack (U := U) fun i => Packed.small (Amplified.toPacked (V i))

variable {X Y : (U.ranked H).cat} (a : (book U B).Chart)

/-- Giving an arrow by a step morphism on a battery:
represent the graph componentwise (`ULPlan.sub_surjective`),
store, then pass to the step. -/
theorem graph_feed (f : Mor ((L).bat a ⊗ₒ X) ((L).bat a ⊗ₒ Y)) (p)
    (h : (P).sub ((L).bat a ⊗ₒ bip X Y) p = (tLeft _).graphSb f) :
    (G).graphSb ((amplified V R).feed a f) =
      (Q).sub (G (bip X Y)) (fun i => (V i).amp.close (a i) (p i)) := by
  refine ((amplified V R).graph_feed a f).trans ?_
  rw [← h]
  exact close_sub V R a (bip X Y) p

private theorem feed_switch (f : Mor ((L).bat a ⊗ₒ X) ((L).bat a ⊗ₒ Y)) :
    (amplified V R).feed a f = switch (openBattery V R a) ((G).map f) := by
  apply (G).graphSb_inj.mp
  rw [switch_graph R.scales.exact]
  exact (amplified V R).graph_feed a f

/-- On component-representable arrows this amounts to using the battery componentwise. -/
theorem feed_map (f : ∀ i, Mor ((K i).bat (a i) ⊗ₒ X.rep i) ((K i).bat (a i) ⊗ₒ Y.rep i)) :
    (amplified V R).feed a ((P).map ((L).bat a ⊗ₒ X) ((L).bat a ⊗ₒ Y) f) =
      (Q).map (G X) (G Y) (fun i => (V i).feed (a i) (f i)) := by
  erw [feed_switch, R.map]
  change
    (Q).map (G X) (G ((L).bat a ⊗ₒ X)) (fun i => ((exposure V a i).app (X.rep i)).inv) ≫ₐ
    _ ≫ₐ (Q).map (G ((L).bat a ⊗ₒ Y)) (G Y) (fun i => ((exposure V a i).app (Y.rep i)).hom) = _
  erw [← ULPlan.map_seq, ← ULPlan.map_seq]
  refine (Q).map_congr _ _ (fun i => ?_)
  change switch (exposure V a i) ((V i).w.F.map (f i)) = _
  apply (V i).w.F.graphSb_inj.mp
  rw [switch_graph (V i).scales.exact, (V i).graph_feed]
  exact ((V i).openChart (V i).matchesWires_of_sound (a i)).choose_spec _

variable {b : ∀ i, (S i).Region}

omit [∀ i, (V i).w.Sound] in
/-- All entries using varying positions. -/
theorem supports_iff (hb : (U.store S).Bank (U.cls b)) (g : R.stock.arr X Y) :
    R.stock.stored.Supports (U.cls b) g ↔
      ∃ (c : ∀ i, (B i).Chart), (∀ i, (B i).loc (c i) ≤ b i) ∧
        ∃ f : ∀ i, Mor ((K i).bat (c i) ⊗ₒ X.rep i) ((K i).bat (c i) ⊗ₒ Y.rep i),
          (Q).map (G X) (G Y) (fun i => (V i).feed (c i) (f i)) = g := by
  constructor
  · intro h
    obtain ⟨s, t, rfl⟩ := R.lift _ hb X Y g h
    have aux (i) : ∃ c f, (B i).loc c ≤ b i ∧ ((S i).Bank (b i) → (V i).feed c f = s i) := by
      by_cases hi : (S i).Bank (b i)
      · obtain ⟨c, hc, f, e⟩ := ((V i).supports_bank_iff hi _).mp (t i)
        exact ⟨c, f, hc, fun _ => e⟩
      · exact ⟨_, 0, ((B i).loc_empty.trans_le bot_le), fun h' => (hi h').elim⟩
    choose c f hc e using aux
    exact ⟨c, hc, f, (Q).map_congr_ae _ _ (((U.store_bank ..).mp hb).mono e)⟩
  · rintro ⟨c, hc, f, rfl⟩
    exact R.supports_map _ X Y _
      (Eventually.of_forall fun i => ((V i).supports_feed ..).mono (hc i))

include R in
/-- After inserting further spectators (even within a desired bank),
the step morphism can be lifted. -/
theorem exists_lift {r} (hr : (U.store S).Bank r) (ha : (book U B).loc a ≤ r)
    (f : Mor ((L).bat a ⊗ₒ X) ((L).bat a ⊗ₒ Y)) :
    ∃ j k, ∃ h : (book U B).Split j a k,
      (book U B).loc k ≤ r ∧
      ∃ g, (L).installCmd h f =
        (P).map ((L).bat k ⊗ₒ X) ((L).bat k ⊗ₒ Y) g := by
  obtain ⟨b, rfl⟩ := U.cls_surjective r
  obtain ⟨c, hc, g, e⟩ := (supports_iff V R hr _).mp
    (((amplified V R).supports_feed a f).mono ha)
  choose k t using fun i => union_chart (a i) (c i)
  choose j h using fun i => (t i).2.1
  choose m l using fun i => (t i).2.2
  have hk : (book U B).loc k ≤ U.cls b := by
    have h' : ∀ᶠ i in U.f, (B i).loc (a i) ≤ b i := ha
    exact h'.mono fun i hi => (t i).1.trans_le (sup_le hi (hc i))
  refine ⟨j, k, split_iff.mpr (Eventually.of_forall h), hk,
    fun i => (K i).installCmd (l i) (g i), (amplified V R).feed_injective k ?_⟩
  rw [Packed.feed_install, feed_map, ← e]
  exact (Q).map_congr _ _ fun i => ((V i).feed_install _ _ (l i)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step
