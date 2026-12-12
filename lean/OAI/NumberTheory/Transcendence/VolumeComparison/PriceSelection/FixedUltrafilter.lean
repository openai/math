module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Probability
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.SelectionCore
import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

/-!
# Keeping the ultrafilter fixed

Variant of the argument without angles. Uses CAT.UL.diagonal
(see credit notice including OpenAI in Schanuel.CAT.PointedLimit). For JointSelection.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open MeasureTheory Filter
open Lockwork
open OAI.NumberTheory.Transcendence.Schanuel.CAT

public lemma lock_ultra (U : Ultrafilter ℕ) (free : U.toFilter ≤ atTop)
    {S : ℕ → Type*} [∀ b, MeasurableSpace (S b)]
    (μ : ∀ b, Measure (S b)) [∀ b, IsProbabilityMeasure (μ b)]
    (P : ∀ b, ℕ → S b → Prop) {δ : ℝ} (hδ : δ < 1)
    (h : ∀ j, ∀ᶠ b in U.toFilter, HP (μ b) δ (P b j)) :
    ∃ a : ∀ b, S b, ∃ᶠ j in atTop, ∀ᶠ b in U.toFilter, P b j (a b) := by
  obtain ⟨X, hx, hp, hin⟩ := bits_of_hp μ P h
  obtain ⟨C, hC, hi, ε, hε, hpre⟩ := peak μ X hx U hδ hp
  obtain ⟨x, xc, hf⟩ := consolidate (l := U.toFilter) hC X (fun _ _ => True) (by
    intro n
    apply Eventually.frequently
    filter_upwards [hpre n] with b hb
    obtain ⟨a, ha⟩ := hb.exists hε
    exact ⟨a, trivial, ha⟩)
  have he n : ∀ᶠ b in U.toFilter, ∃ a, pre n (X b a) = pre n x :=
    (Ultrafilter.frequently_iff_eventually.mp (hf n)).mono fun _ ⟨a, _, e⟩ => ⟨a, e⟩
  have : UL.Free U := UL.Free.of_nat free
  obtain ⟨d, hd, ha⟩ := UL.diagonal he
  obtain ⟨s, hs, hs'⟩ := eventually_iff_exists_mem.mp ha
  have : ∀ b, Nonempty (S b) := fun b => Measure.nonempty_of_neZero (μ b)
  choose! a hw using hs'
  refine ⟨a, (hi x xc).mono fun j xj => ?_⟩
  filter_upwards [hs, hd.eventually (eventually_ge_atTop j)] with b hb jd
  exact hin _ _ _ ((pre_eq.mp (hw b hb) j jd).trans xj)

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
