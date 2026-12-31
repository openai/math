module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salad
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Morsel
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Ring

/-! Passing claims and fees to salads. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
open PIT Filter
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {M : Machine I} {p : Lamps M} {s : Station I}
    {a b : Batch M.N} {x : Qty} {vol : Qty → ℝ} {P Q : Plate p}

lemma Calories.mass (k : Calories s p vol)
    (ha : Swarm s x a) {m : Stamping a} (v : m.Valid s) :
    Tendsto (m.mass s) s.U.f (𝓝 (len _ (meal s.U p a) / vol x)) := by
  rw [k.iff ha.toShoal ha.white v, div_mul_cancel₀ _ (k.pos ha.white).ne']
  exact len_meal (k.hasRoom ha)

section

variable (l : ∀ i X, (p i).ν X = len _ X)
include l

lemma subtle_morsel (h : HasRoom s.U p a) (X Y : Sides p a) :
    Subtle s p X Y ↔ morsel s.U p X ≤ morsel s.U p Y := by
  simp only [Subtle, Thin, l, morsel_le_iff h]

lemma both_morsel (h : HasRoom s.U p a) (X Y : Sides p a) :
    Both s X Y ↔ morsel s.U p X = morsel s.U p Y := by
  rw [Both, subtle_morsel l h, subtle_morsel l h, le_antisymm_iff]

lemma sends_morsel (ha : HasRoom s.U p a) (hb : HasRoom s.U p b)
    {f : Tape M a b} (hf : f.Sends s P Q) {u : Receipts M a} {v : Receipts M b}
    (hu : Receipts.Valid s.U u) (hv : Receipts.Valid s.U v) :
    (mealMap s.U p f).push (morsel s.U p (P.claim u)) ≤ morsel s.U p (Q.claim v) := by
  rw [← morsel_push ha hb, ← subtle_morsel l hb]
  exact hf u v hu hv

lemma fills_morsel (ha : HasRoom s.U p a) (hb : HasRoom s.U p b)
    {f : Tape M a b} (hf : f.Fills s P Q) {u : Receipts M a} {v : Receipts M b}
    (hu : Receipts.Valid s.U u) (hv : Receipts.Valid s.U v) :
    morsel s.U p (Q.claim v) ≤ (mealMap s.U p f).push (morsel s.U p (P.claim u)) := by
  rw [← morsel_push ha hb, ← subtle_morsel l hb]
  exact hf u v hu hv

lemma len_claim (k : Calories s p vol) (r : Reckons s p)
    (ha : Swarm s x a) {u : Receipts M a} (hu : Receipts.Valid s.U u) {d : ℝ}
    (h : ∀ A m, OrdMark s x A m → Tendsto (plateQuote s P Q A m) s.U.f (𝓝 d)) :
    len _ ((morsel s.U p (P.claim u)).defect (morsel s.U p (Q.claim u))) =
      len _ (meal s.U p a) * (d / vol x) := by
  obtain ⟨_, v⟩ := ha.floats
  have e := (r ha hu).rate h v.valid (k.mass ha v.valid)
  unfold feeQuote at e
  simp only [l] at e
  refine (tendsto_nhds_unique (defect_morsels (k.hasRoom ha) _ _) e).trans ?_
  ring
end

lemma Calories.salad (k : Calories s p vol) (g : Wealth M) (r : Reckons s p)
    (l : ∀ i X, (p i).ν X = len _ X) :
    Salad s p vol where
  sends ha hb _ _ _ hf :=
    sends_morsel l (k.hasRoom ha) (k.hasRoom hb) hf (ha.forms g) (hb.forms g)
  fills ha hb _ _ _ hf :=
    fills_morsel l (k.hasRoom ha) (k.hasRoom hb) hf (ha.forms g) (hb.forms g)
  rate ha _ _ _ h :=
    len_claim l k r ha (ha.forms g) h
  order ha _ _ h :=
    (subtle_morsel l (k.hasRoom ha) _ _).mp ((r ha (ha.forms g)).order h)
  bot ha :=
    ((both_morsel l (k.hasRoom ha) _ _).mp (r ha (ha.forms g)).bot).trans (morsel_bot ..)
  top ha :=
    ((both_morsel l (k.hasRoom ha) _ _).mp (r ha (ha.forms g)).top).trans (morsel_top ..)
  min ha P Q :=
    ((both_morsel l (k.hasRoom ha) _ _).mp ((r ha (ha.forms g)).min P Q)).trans (morsel_inf ..)
  max ha P Q :=
    ((both_morsel l (k.hasRoom ha) _ _).mp ((r ha (ha.forms g)).max P Q)).trans (morsel_sup ..)
  alt ha P h _ hu := by
    have w := k.hasRoom ha
    have f := sends_morsel l w w (h ha ha (.id _ _)) hu (ha.forms g)
    have e := sends_morsel l w w (h ha ha (.id _ _)) (ha.forms g) hu
    rw [mealMap_id, Mor.aid_push] at f e
    exact le_antisymm f e

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
