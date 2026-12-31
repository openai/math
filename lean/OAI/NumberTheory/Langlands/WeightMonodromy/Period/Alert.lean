module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge.Raw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay

/-!
# Arithmetic budget assertions

For calibration in a Bay.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-- Norm-square budget. -/
def Challenge.cash (c : Challenge) : ℝ := c.hidden * (c.P.d : ℝ)^2

namespace Bay

variable {r : Run} (b : Bay r)

/-- Readings per marker. -/
abbrev Scan := (i : ℕ) → b.Mark i → Reading (r.Page i)

def coords (T : Set r.C.I) : b.Scan :=
  fun i _ => r.c.coords (r.t i) T

/-- Mask probes, one per row. -/
def masks (j : Fin r.C.amp) (s : Bool)
    (a : r.C.Ax → (i : ℕ) → b.Mark i → r.C.Ax → (r.P.sheet s).O)
    (ha : ∀ k i m, r.c.Prim s (a k i m) k)
    (k : r.C.Ax) : b.Scan :=
  fun i m => (ha k i m).read (r.t i) j

def raw (θ : r.Ship) (l : r.C.Tags)
    (tag : (i : ℕ) → b.Mark i → r.C.Tags → r.First i)
    (h : ∀ i m, ∃ k, tag i m k = 1) : b.Scan :=
  fun i m => r.c.rawRead (r.t i) (b.label i (θ i) m) l (tag i m) (h i m)

/-- Output of the page directions at one width. Intended only for
resident layouts. Negative means hidden variation *within* each
fiber (argument reads what is still visible). -/
structure Rays (X : Type*) where
  pos (θ : r.Ship) : b.Scan → X
  neg (θ : r.Ship) : b.Scan → X

variable {b}

/-- A common state within budget in the broad window. -/
structure Funded {X : Type*} [Dist X] [Zero X] (R : b.Rays X) (x : X) : Prop where
  bound : dist x 0 ^ 2 ≤ r.c.cash
  bank_neg (θ : r.Ship) (T : Set r.C.I) (h : r.c.bank ⊆ T) :
    r.c.cash ≤ pairing x (R.neg θ (b.coords Tᶜ))
  fresh_neg (θ : r.Ship) (T : Set r.C.I) (h : T ⊆ r.c.bankᶜ) :
    0 ≤ pairing x (R.neg θ (b.coords Tᶜ))
  fresh (θ : r.Ship) (h : ∀ i, (θ i).j ≤ r.J i)
      (f : b.Scan) (hf : ∀ i m, r.c.Fresh (r.t i) (f i m)) :
    0 ≤ pairing x (R.pos θ f)
  raw (θ : r.Ship) (l : r.C.Tags) (h : ∀ i, (θ i).j = r.shift i l)
      (tag : (i : ℕ) → b.Mark i → r.C.Tags → r.First i)
      (ht : ∀ i m, ∃ k, tag i m k = 1) :
    0 ≤ pairing x (R.pos θ (b.raw θ l tag ht))

/-- Mask prefix bound and existence of the state. -/
structure Alert {X : (ℕ → PosReal) → Type*} [∀ w, Dist (X w)] [∀ w, Zero (X w)]
    (R : (w : ℕ → PosReal) → b.Rays (X w)) : Prop where
  masks (w) (θ : r.C.Ax → r.Ship) (h : ∀ k, b.Resident w (θ k))
      (j : Fin r.C.amp) (s : Bool)
      (a : r.C.Ax → (i : ℕ) → b.Mark i → r.C.Ax → (r.P.sheet s).O)
      (ha : ∀ k i m, r.c.Prim s (a k i m) k)
      (z : X w) :
    2 * ∑ k, pairing z ((R w).pos (θ k) (b.masks j s a ha k)) ≤
      dist z 0 ^ 2 + (r.P.d : ℝ)^2
  funds : ∃ x, Funded (R b.W₁) x

end Bay

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
