module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.BudgetAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade
public import OAI.NumberTheory.Langlands.BenchLiberate

/-!
# Trial words for row insertion and clearing, interface

Data at one endpoint of the sweep. The target evaluation is one
grade `z`, cost-normalized by the price of a marker `m`. A trial word is
a small positive width piece `C` ending with `m` and containing a bank.
We aspire to replace `z` by contexts with the word taken off and a single
bank marker reinserted; this allows column generation from cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Console

open Supply Filter

/-- The passive-arrow cost used in Positive.
Live assumes scale one. -/
def cost {B : Bench} {W : Heart} (e : B.Eye W) : Supply.Cost B.N where
  rank := B.rank
  cost f := e.cost (B.F.map f)

abbrev Grade := Token → ℤ

/-- Single year trial input. -/
structure Trial (n : ℕ) where
  C : Tokens
  template : Marker
  /-- Grade behind C. -/
  t : Grade
  /-- Virtual grades, with marker reinserted. -/
  v : Fin n → Grade

namespace Trial

variable {n : ℕ} (T : Trial n)

@[instance_reducible]
def bank : Bank := ⟨n, T.template⟩

/-- Small admissible test with positive margin. -/
structure Good (F : Face) (K : Kit) (m : Marker) (z : Grade) (a δ : ℝ) : Prop where
  test : TestWord F K a T.C m
  plain : T.C.Plain
  margin : Margin F δ T.C
  fits : T.bank.Fits K T.C m
  target : T.t + deg T.C = z
  behind (j) : T.t + deg (T.bank.word j) = T.v j

/-- Input terms with these grades are eligible for the Positivity test. -/
def Eligible (F : Face) (K : Kit) (R : ℝ) (x : Grade) : Prop :=
  ∃ A : Tokens, Box F K R A ∧ Disjoint A T.C ∧ K.Before A T.bank.union ∧ x + T.t = deg A

end Trial

/-- Mass of a packet ignoring grades. -/
def load {B : Bench} (x : Pkt B.N Grade) : ℝ :=
  ∑ a, B.rank (x.term a).aux

variable {I : Type} (U : UFrame I)
variable {B : I → Bench} {W : I → Heart} {R : ∀ i, Graded (B i).N Grade}
variable {e : ∀ i, (B i).Eye (W i)} (S : ∀ i, Screen (R i) (e i))

/-- Input for the row-clearing league. `tips` are the packet inputs on which a
blocking transformation must be cheap. `stock` are cells allowed as generators.

* We have a year-varying grade `z`, funded, and we evaluate there with
  a spectator `σ` normalizing by the final marker.
* For every finite list of tips, there are trials at arbitrarily small
  width and **then** with arbitrarily many (fixed, year-independent) markers.
  The positive margin may depend on the width, not the bank size.
* Each virtual grade is staked (funded and paid) with normalized spectator,
  and we have its cell in stock.
* Tips on the list are represented by eligible packets, bounds independent
  of width. -/
structure Racetrack (F : Face) (K : I → Kit) (s : I → Scale)
    (m : I → Marker) (z : I → Grade) (σ : ∀ i, (B i).N)
    (stock tips : (∀ i, (S i).H.C) → Prop) : Prop where
  face : F.Nonempty
  live : ∀ᶠ i in U.f, Live (e i) ∧ (B i).HasSpread ∧ Spigot.Supply (B i).rank
  positive : ∃ vol, Positive U K F s (fun i => (R i).book) (fun i => cost (e i)) vol
  target : ∀ᶠ i in U.f, (S i).allowed (z i) ∧ (B i).rank (σ i) = 1 / (s i).unit (m i)
  trials (D : Finset (∀ i, (S i).H.C)) : (∀ X ∈ D, tips X) →
    ∃ M : ℝ, ∀ a, 0 < a → ∃ δ, 0 < δ ∧ ∀ n, 0 < n →
      ∃ T : I → Trial n,
        (∀ᶠ i in U.f, (T i).Good F (K i) (m i) (z i) a δ) ∧
        (∀ X ∈ D, ∀ᶠ i in U.f, ∃ x : Pkt (B i).N Grade,
          (S i).j x = X i ∧ load x ≤ M ∧ ∀ b, (T i).Eligible F (K i) M (x.term b).g) ∧
        (∀ j, stock (fun i => (S i).j (Pkt.atom (-(T i).v j) (tUnit (B i).N)))) ∧
        ∀ j, ∃ τ : ∀ i, (B i).N,
          Staked U S (fun i => Pkt.atom ((T i).v j) (τ i)) ∧
            ∀ᶠ i in U.f, (B i).rank (τ i) = 1 / (s i).unit ((T i).bank.mark j)

end OAI.NumberTheory.Langlands.LatticeModifications.Console
