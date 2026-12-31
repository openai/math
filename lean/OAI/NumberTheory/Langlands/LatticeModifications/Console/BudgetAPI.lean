module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Screen

/-!
# Simultaneous PP measures, ABI

Fund countably many packet evaluations with a tight tail on the test packets.
Everything is annual; discreteness or measure compactness not needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open Filter

variable {I : Type} (U : UFrame I) {G : Type} [AddCommGroup G]
variable {B : I → Bench} {W : I → Heart} {R : ∀ i, Graded (B i).N G}
variable {e : ∀ i, (B i).Eye (W i)} (S : ∀ i, Screen (R i) (e i))

/-- A packet context is eventually funded with evaluation cost eventually bounded. -/
structure Staked (y : ∀ i, Pkt (B i).N G) : Prop where
  funded : ∀ᶠ i in U.f, (S i).Funded (y i)
  paid : ∃ C : ℝ, ∀ᶠ i in U.f, ∀ X,
    len (W i).C ((S i).E (y i) X) ≤ C * len (S i).H.C X

variable {α β : Type}

/-- Tight budgets: each display eventually comes with funding and costs at most a
constant times the Screen measure; test packets have bounded mass and in the limit
lose no mass outside finite lists of displayed costs. -/
structure Tight (x : α → ∀ i, Pkt (B i).N G) (y : β → ∀ i, Pkt (B i).N G) : Prop where
  staked (b) : Staked U S (y b)
  bound (a) : ∃ C : ℝ, ∀ᶠ i in U.f, len (S i).H.C ((S i).j (x a i)) ≤ C
  tail (s : Finset α) {ε : ℝ} (he : 0 < ε) : ∃ (t : Finset β) (r : β → ℝ),
    (∀ b, 0 ≤ r b) ∧ ∀ᶠ i in U.f,
      let toll := fun X => len (S i).H.C X -
        ∑ b ∈ t, r b * len (W i).C ((S i).E (y b i) X)
      (∀ X, 0 ≤ toll X) ∧ ∀ a ∈ s, toll ((S i).j (x a i)) ≤ ε

class BudgetLaw : Prop where
  /-- Any countable families of tests and displays admit such a tight budget,
  provided the raw cost of **each pair individually** is eventually bounded. -/
  allocate {I : Type} (U : UFrame I) [U.CI] {G : Type} [AddCommGroup G]
    {B : I → Bench} {W : I → Heart} (R : ∀ i, Graded (B i).N G)
    {e : ∀ i, (B i).Eye (W i)} (h : ∀ i, Live (e i))
    {α β : Type} [Countable α] [Countable β]
    (x : α → ∀ i, Pkt (B i).N G) (y : β → ∀ i, Pkt (B i).N G)
    (bound : ∀ a b, ∃ C : ℝ, ∀ᶠ i in U.f,
      (B i).rank (((x a i).mul (y b i)).val (R i)) ≤ C) :
    ∃ S : ∀ i, Screen (R i) (e i), Tight U S x y

end OAI.NumberTheory.Langlands.LatticeModifications.Console
