module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.FrameAPI
public import OAI.ArithmeticGeometry.Langlands.Pack.Box

/-!
# Real tile exposure (interface)

Simultaneous choice of transversal for all shear parameters within
any budget. Small expansion of a box pair bounds leakage between
tile readings (strong prediction form), while large expansion costs
even conditional entropy. Two variants: shear and probe.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

open Real ArithmeticGeometry.Langlands.Pack
open scoped Pointwise

variable {r c f : ℕ} {P : Type}

def probe (B : Fin r → ℝ) (u : P → ℝ) (x : Word r c f × P) : Word r c f :=
  (x.1.1, x.1.2 - fun i => Cell.floor c f (B i * u x.2))

def probePerm (B : Fin r → ℝ) (u : P → ℝ) : Equiv.Perm (Word r c f × P) where
  toFun x := (probe B u x,x.2)
  invFun x := ((x.1.1, x.1.2 + fun i => Cell.floor c f (B i * u x.2)),x.2)
  left_inv _ := Prod.ext (Prod.ext rfl (sub_add_cancel ..)) rfl
  right_inv _ := Prod.ext (Prod.ext rfl (add_sub_cancel_right ..)) rfl

/-- Coarse and total bit counts (in nats) round up the prescribed scales. -/
structure Scales (c f : ℕ) (m prec : ℝ) : Prop where
  coarse : exp m ≤ Digit.N c
  coarse' : Digit.N c ≤ exp (m+1)
  full : exp prec ≤ Digit.N (c+f)
  full' : Digit.N (c+f) ≤ exp (prec+1)

structure ShearTests (S : Tile c f) (W : Box ℝ) (prec err : ℝ)
    (A B : Fin r → ℝ) (a : ℝ) : Prop where
  predict : ∀ {extra}, W.Small prec extra a W.carrier →
    Predicted (FinLaw.unif _) (S.high A) (S.low B) (extra + err)
  predict_pair : ∀ {extra}, W.Small prec extra a W.carrier →
    ∀ neg : Bool, Predicted (FinLaw.unif (Word r c f × Word r c f))
      (fun x => S.high A (if neg then x.2 - x.1 else x.1 + x.2))
      (fun x => (S.low B x.1,x.2)) (extra + err)
  thin : W.Thin prec ((FinLaw.unif _).condEntropy (S.high A) (S.low B) + err)
    a W.carrier

structure ProbeTests (S : Tile c f) (W : Box ℝ) (prec err : ℝ)
    (A B : Fin r → ℝ) (a : ℝ) [Fintype P] [Nonempty P] (u : P → ℝ) : Prop where
  predict : ∀ {D : Set ℝ} {extra}, (∀ x, u x ∈ D) → W.Small prec extra a D →
    Predicted (FinLaw.unif _) (fun x => S.high A x.1) (probe B u) (extra + err)
  thin : Function.Injective u →
    ∀ {D : Set ℝ}, (∀ x, u x ∈ D) →
      ∀ (t : Finset ℝ), D + D ⊆ (t : Set ℝ) →
      ∀ {z : ℝ}, (t.card : ℝ) ≤ exp z * Fintype.card P →
        W.Thin prec
          ((FinLaw.unif _).condEntropy (fun x => S.high A x.1) (probe B u) + z + err) a D

structure Exposure (r : ℕ) (C : ℝ) (S : Tile c f) (W : Box ℝ) (prec : ℝ) : Prop where
  shear : ∀ {A B : Fin r → ℝ} {a J : ℝ}, W.err ≤ J →
    (∀ i, |A i| ≤ exp J) → (∀ i, |B i| ≤ exp J) →
    |A ⬝ᵥ B - a| ≤ exp (J - prec) →
    ShearTests S W prec (C * J) A B a
  probe : ∀ {A B : Fin r → ℝ} {a J : ℝ} {P : Type} [Fintype P] [Nonempty P]
    {u : P → ℝ}, W.err ≤ J →
    (∀ i, |A i| ≤ exp J) → (∀ i x, |B i * u x| ≤ exp J) →
    (∀ x, |(A ⬝ᵥ B - a) * u x| ≤ exp (J - prec)) →
    ProbeTests S W prec (C * J) A B a u

class ExposureAPI : Prop where
  bits {m prec : ℝ} : 0 ≤ m → m ≤ prec → ∃ c f, Scales c f m prec
  zero {W : Box ℝ} : W.Valid → ∀ prec D, W.Small prec W.err 0 D
  choose (r : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {W : Box ℝ}, W.Valid → ∀ {c f prec}, Scales c f W.m prec →
      ∃ S : Tile c f, Exposure r C S W prec

/-- Cost of converting raw tags to cellular ones. Independent of tile. -/
structure RawTests (r c f : ℕ) (C : ℝ) : Prop where
  high : ∀ {A : Fin r → ℝ} {J : ℝ}, 1 ≤ J → (∀ i, |A i| ≤ exp J) →
    Predicted (FinLaw.unif (Word r c f)) (fun x => highTier A (rawTier x))
      (fun x => (highPerm A x).1) (C * J)
  low : ∀ {B : Fin r → ℝ} {J : ℝ}, 1 ≤ J → (∀ i, |B i| ≤ exp J) →
    Predicted (FinLaw.unif (Word r c f)) (fun x => lowTier B (rawTier x))
      (fun x => (lowPerm B x).2) (C * J)
  shift : ∀ {Ω : Type} (p : FinLaw Ω) (X Y : Ω → Fin r → Cell c f),
    Predicted p (fun x i => Cell.raw (X x i) - Cell.raw (Y x i)) (fun x => X x - Y x) C

class RawAPI : Prop where
  tests (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ c f : ℕ, RawTests r c f C

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
