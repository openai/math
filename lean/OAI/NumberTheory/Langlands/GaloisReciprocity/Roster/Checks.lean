module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Roster
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Terrain
public import OAI.NumberTheory.Langlands.TermSubst

/-!
# Finite tests for station interpretation limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Roster
open ArithmeticIntersections Packet

/-- Rank assertions, local splitting assertions and approximation budgets.
Rank assertions: signed combination with weights w at most c, on
a probe-length (`t.L`) box, units normalized. -/
inductive Check (σ : Roster) (t : Terrain)
  | gen {n : ℕ} {a : Fin n → Mat} (w : Fin n → ℝ)
      (e : ∀ i, PPTerm σ.V (a i)) (c : ℝ)
  | joint (p : t.good) {n : ℕ} {a : Fin n → Mat} (w : Fin n → ℝ)
      (e : ∀ i, PPTerm σ.Local (a i)) (c : ℝ)
  | split (p : t.good) (i : ℤ) (u v : σ.S Mat.one) (x : σ.V Mat.one)
  | pay {a : Mat} (ε c : ℝ) (x : σ.V a)

variable {σ τ : Roster} {t : Terrain}

def Map.check (f : σ.Map τ) : σ.Check t → τ.Check t
  | .gen w e c => .gen w (fun i => (e i).rename f.v) c
  | .joint p w e c => .joint p w (fun i => (e i).rename f.pitched) c
  | .split p i u v x => .split p i (f.s u) (f.s v) (f.v x)
  | .pay ε c x => .pay ε c (f.v x)

/-- Includes arbitrarily fine approximation budgets for each name. -/
def Funded (s : Set (σ.Check t)) : Prop :=
  ∀ {a} (x : σ.V a) (ε : ℝ), 0 < ε → ∃ c, Check.pay ε c x ∈ s

end OAI.NumberTheory.Langlands.GaloisReciprocity.Roster
