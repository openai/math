/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LinearQueries
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison

/-!
# Passing in order
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

namespace CuspComparison
open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

section
variable [Digit] [Arena.Facts]
variable {α : Type} {B : Batch α} [B.VanishingBatch] (K : LogScale B.U)
variable (m : ∀ i, Meter (B.arena i)) (u : Inner α) (t : Therm)
variable {ι : Type} [Fintype ι]

def fracSum (c : ι → ℂ) {L : DigitBand ι} (x : Labels L) : ℂ :=
  ∑ j, c j * part j x

/-- Order claims on any representatives of full bands.
Can use `key` = sequence index, outer index, k itself, etc. -/
structure PhaseOrderTransfer (ι : Type) [Fintype ι] : Prop where
  stable {a : FullBand B t ι}
    {x y : Raw (B.deepIn u) (FullLabels ι)}
    (hx : x.Shows (a.fullIn u)) (hy : y.Shows (a.fullIn u))
    {β : Type} (key : (α × ℕ) → β) (z : ∀ i : α × ℕ, FullLabels ι i → ℂ) :
    let passes v := Pass (u.both B.U) (fun i => K.height i.1) key (fun i => m i.1) t.u v z
    passes x → passes y
  up {a b : FullBand B t ι} (h : a ≤ b)
    {x y : Raw (B.deepIn u) (FullLabels ι)}
    (hx : x.Shows (a.fullIn u)) (hy : y.Shows (b.fullIn u))
    (c : (α × ℕ) → ι → ℂ)
    {β : Type} (key : (α × ℕ) → β) (C : ℝ) :
    let z (i) (j : FullLabels ι i) := fracSum (c i) j
    let passes v := Pass (u.both B.U) (fun i => K.height i.1) key (fun i => m i.1) t.u v z
    (∀ᶠ i in u.both B.U, (∀ j, ‖c i j‖ ≤ C) ∨ (∀ j, ‖z i j‖ ≤ C)) →
    passes x → passes y
  measure {g a : FullBand B t ι}
    (marker : g.StepAt 0)
    {x : Raw (B.deepIn u) (FullLabels ι)} (hx : x.Shows (a.fullIn u))
    {p : ℝ} (hp : 0 ≤ p) :
    a.sq g = algebraMap ℝ _ p ↔
    Tendsto (fun i => dist (x i) ((radial i.2).step (B.arena i.1) t 0)^2 /
      Real.log (K.height i.1)) (u.both B.U) (𝓝 p)
  room (n : ℕ) (i : ι) : Region.dark 0 ≤ radial n i
  tie {a b : FullBand B t ι}
    {κ : Type} [Finite κ]
    (z : ∀ i : α × ℕ, κ → FullLabels ι i → ℂ)
    (lead : (α × ℕ) → κ ↪ ι) (D : ℝ) (dpos : 0 ≤ D)
    (blocks : ∀ᶠ i in u.both B.U, Blocks (lead i) 0 D (z i)) :
    let f := u.both B.U
    let k (i : α × ℕ) := K.height i.1
    let pureAbove (g a : FullBand B t ι) :=
      a.Pure ∧ g ≤ a ∧
      (∃ C : ℝ, a.length - g.length ≤ algebraMap ℝ _ C)
    let wins (a : FullBand B t ι) :=
      ∃ x : Raw (B.deepIn u) (FullLabels ι), x.Shows (a.fullIn u) ∧
        Tendsto (fun i => dist (x i) ((radial i.2).step (B.arena i.1) t 0)^2 /
          Real.log (k i)) f (𝓝 (Nat.card κ * t.width^2)) ∧
        ∀ j, Pass f k k (fun i => m i.1) t.u x (fun i => z i j)
    wins a → wins b → a.sq b = 0 ∧
      ∀ g : FullBand B t ι, g.Pure → pureAbove g a → pureAbove g b → a = b

end

def PhaseOrderLaws : Prop :=
  ∀ [Digit] [Arena.Facts] {α : Type} {B : Batch α} [B.VanishingBatch]
    (K : LogScale B.U) (_ : B.Trace K) (m : ∀ i, Meter (B.arena i))
    (_ : ∀ᶠ i in B.U, ∃ toll, (m i).Laws (K.height i) toll)
    (u : Inner α) (t : Therm) (ι : Type) [Fintype ι], PhaseOrderTransfer K m u t ι

variable [Digit] {α β γ : Type}

lemma Pass.coarse {l : Filter α} {A : α → Arena} {m : ∀ i, Meter (A i)} {k : α → ℝ}
    {t : ℝ} {X : α → Type} {x : ∀ i, A i (X i)} {z : ∀ i, X i → ℂ}
    {key : α → β} (h : Pass l k key m t x z) (p : β → γ) :
    Pass l k (p ∘ key) m t x z := by
  rintro Q _ w s ⟨C,b⟩
  exact h _ (fun i => w (p i)) (fun _ => s _) ⟨C,fun _ => b _⟩

/-- Relate full-band readings for all choices of inner ultrafilters
to the iterated-filter one. -/
lemma pass_curry {l : Ultrafilter α} {A : α × ℕ → Arena} {m : ∀ i, Meter (A i)}
    {k : α × ℕ → ℝ} {t : ℝ} {X : α × ℕ → Type} {x : ∀ i, A i (X i)} {z : ∀ i, X i → ℂ}
    {key : α × ℕ → β} :
    Pass ((l : Filter α).curry atTop) k key m t x z ↔
      ∀ u : Inner α, Pass (u.both l) k key m t x z := by
  constructor
  · intro h u Q _ w s b
    exact (h Q w s b).mono_left fun s => u.via_limit l (P := fun i => i ∈ s)
  · intro h Q _ w s b S hS
    suffices ∀ P : α × ℕ → Prop, (∀ u : Inner α, ∀ᶠ i in u.both l, P i) →
        ∀ᶠ i in l, ∀ᶠ n in atTop, P (i,n) from this _ (fun u => h u Q w s b hS)
    intro P g
    have localize (i) : ∃ u : Ultrafilter ℕ, ↑u ≤ (atTop : Filter ℕ) ∧
        ((∀ᶠ n in u, P (i,n)) → ∀ᶠ n in atTop, P (i,n)) := by
      by_cases H : {n | P (i,n)} ∈ (atTop : Filter ℕ)
      · exact ⟨_,Ultrafilter.of_le _,fun _ => H⟩
      rw [mem_iff_ultrafilter] at H
      push Not at H
      obtain ⟨u,hu,e⟩ := H
      exact ⟨u,hu,fun h => (e h).elim⟩
    choose v hv e using localize
    have a := g ⟨v,hv⟩
    rw [Inner.eventually_both] at a
    exact a.mono e

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
