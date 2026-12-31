module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Budget
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
# FeeKit requests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable {I : Type} {J : I → Type} {M : Machine I}

/-- Weighed mass at a stamp array. -/
def loadMass (s : Station I) [∀ i, Fintype (J i)]
    (m : ∀ i, J i → Marker) (E : ∀ i, J i → M.N i) (i : I) : ℝ :=
  ∑ j, (M.bench i).rank (E i j) * (s.s i).unit (m i j)

variable (s : Station I)

/-- Minute at marker. -/
def Lightly (p : Lamps M) (m : ∀ i, J i → Marker) (X : ∀ i, J i → (p i).C) :=
  Minute s.U (fun i j => (p i).ν (X i j) / (s.s i).unit (m i j))

/-- Elementary shape: receipt fees. -/
def FeeActs (p : Lamps M) :=
  ∀ {J : I → Type} (A : ∀ i, J i → Tokens) (m : ∀ i, J i → Marker) (x),
    Roll s x A m → ∀ r : ∀ i, J i → Slip M i,
    (∀ᶠ i in s.U.f, ∀ j, (r i j).Valid (A i j)) →
    let fee := fun i j => (p i).eye.map ((r i j).map (A i j))
    Lightly s p m (fun i j => (fee i j).ker.obj) ∧
    Lightly s p m (fun i j => (fee i j).range.quot)

variable {s}

structure Soundings (s : Station I) (p : Lamps M) : Prop where
  fees : FeeActs s p
  reckon : Reckons s p
  ceiling {a : Batch M.N} {m : Stamping a} {x} {r : Receipts M a} {P Q : Plate p} {δ : ℝ} :
    Floats s x m → Receipts.Valid s.U r → OrdLEUpTo s x P Q δ →
    ∀ ε > 0, ∀ᶠ i in s.U.f,
      feeQuote P Q r i ≤ Stamping.mass s m i * δ + ε

/-- Bounded ambient cost at marks (on hand). -/
def Margined (s : Station I) (p : Lamps M) :=
  ∀ x A m, Mark s x A m → RoleSpare s.U A →
    ∃ c, ∀ᶠ i in s.U.f, (p i).ν ((p i).eval (M.V i (A i))) / s.unit m i ≤ c

/-- Bounded ambient cost on swarms; nears zero if mass does. -/
structure Loaded (s : Station I) (p : Lamps M) : Prop where
  bounded {x} {a : Batch M.N} : Swarm s x a →
    ∃ c, ∀ᶠ i in s.U.f, (p i).ν (glow p a i) ≤ c
  dust {x} {a : Batch M.N} {m : Stamping a} :
    Floats s x m → Tendsto (Stamping.mass s m) s.U.f (𝓝 0) →
      Thin s p (glow p a)

/-- Pass from per-entry neutrality to aggregate neutrality. -/
def Sails (s : Station I) (p : Lamps M) :=
  ∀ {J : I → Type} [∀ i, Fintype (J i)]
    (A B : ∀ i, J i → Tokens) (m : ∀ i, J i → Marker)
    (X : ∀ i, J i → M.N i) {a b : Batch M.N} (f : Tape M a b)
    (cell : ∀ i j, (M.bench i).Arr (M.V i (A i j)) (M.V i (B i j))),
    (∃ c, ∀ᶠ i in s.U.f, loadMass s m X i ≤ c) →
    (∀ᶠ i in s.U.f,
      ∃ (l : Dial M i (a i) (A i) (X i)) (r : Dial M i (b i) (B i) (X i)),
        l.Diagonal r (f.val i) (cell i)) →
    Lightly s p m (fun i j => ((p i).eye.map (cell i j)).ker.obj) →
    Lightly s p m (fun i j => ((p i).eye.map (cell i j)).range.quot) →
    f.Neutral s p

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
