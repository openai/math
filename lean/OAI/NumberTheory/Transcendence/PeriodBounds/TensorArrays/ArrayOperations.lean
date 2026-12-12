module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.CommonScale
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

/-!
# Literal operations on arrays

Including the witness on variables for scalar mixing.
References and prior work as in `Run`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Blend

open Tablet OAI.NumberTheory.Transcendence.Schanuel.Presentation Matrix

variable {I J X : Type}

abbrev Copies (I X : Type) := Σ _ : I, X
abbrev copies (I : Type) [Fintype I] (p : Tablet X) : Tablet (Copies I X) :=
  sigma fun _ => p

/-- Block scalar matrix, on outputs. -/
abbrev mix (X : Type) [DecidableEq X] (A : Matrix J I ℂ) :
    Matrix (Copies J X) (Copies I X) ℂ :=
  .of fun y x => A y.1 x.1 * (1 : Matrix X X ℂ) y.2 x.2

def Swap [Fintype X] [DecidableEq X] (p q : Tablet X) (f : ValuationType) (L : ℝ) : Prop :=
  p.Literal q 1 f L ∧ q.Literal p 1 f L

variable [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]

/-- A block scalar matrix is a literal witness, with the stated bound on
entries (in particular one can use an operator norm bound). -/
structure Recipe (p : Tablet X) (A : Matrix J I ℂ) (f : ValuationType) (L : ℝ) : Prop where
  literal : (copies I p).Literal (copies J p) (mix X A) f L
  scaled [DecidableEq J] :
    ∃ W, (copies I p).clay.Tinted (copies J p).clay W f L ∧
      (copies I p).Pass (copies J p) (mix X A) W ∧
      (∀ (c : ℂ) (hc : c ≠ 0),
        (copies I p).Pass ((copies J p).scale c hc) (mix X (c • A)) W) ∧
      (∀ v j w, (W *ᵥ v) (slot (fun _ : J => p) j w) =
        ∑ i, A j i * v (slot (fun _ : I => p) i w))

section

variable (T : I → Type) [∀ i, Fintype (T i)] (p : ∀ i, Tablet (T i))

abbrev select (e : J → I) : Matrix (Σ j, T (e j)) (Sigma T) ℂ :=
  probe (fun z => ⟨e z.1,z.2⟩)

structure Parts (f : ValuationType) (L : ℝ) : Prop where
  output i : (sigma p).Literal (p i) (probe (Sigma.mk i)) f L
  input i : (p i).Literal (sigma p) (probe (Sigma.mk i))ᵀ f L
  extract (J : Type) [Fintype J] (e : J → I) :
    (sigma p).Literal (sigma (fun j => p (e j))) (select T e) f L
  insert (J : Type) [Fintype J] (e : J → I) :
    (sigma (fun j => p (e j))).Literal (sigma p) (select T e)ᵀ f L

variable [DecidableEq I] [∀ i, DecidableEq (T i)]
    (U : I → Type) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (q : ∀ i, Tablet (U i))

structure Weaves (f : ValuationType) (L : ℝ) : Prop where
  merge (A : ∀ i, Matrix (U i) (T i) ℂ) :
    Swap ((sigma p).merge (sigma q) (blockDiagonal' A))
      (sigma (fun i => (p i).merge (q i) (A i))) f L
  guardAlong (A : ∀ i, Matrix (U i) (T i) ℂ) :
    Swap ((sigma p).guardAlong (sigma q) (blockDiagonal' A))
      (sigma (fun i => (p i).guardAlong (q i) (A i))) f L

end

abbrev spread (I X : Type) : Matrix (Copies I X) X ℂ :=
  probe (fun z => z.2)

structure Duplications (f : ValuationType) (L : ℝ) : Prop where
  project (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (p : Tablet X) (A : Matrix X X ℂ) (ha : Surj A) (P : Matrix Y X ℂ) (h : Surj P)
    (he : P * A = P) :
    Swap ((p.join (p.push A ha)).push P h) (p.push P h) f L
  spread (X : Type) [Fintype X] (p : Tablet X) (I : Type) [Fintype I] :
    p.Literal (copies I p) (spread I X) f L ∧
    (copies I p).Literal p (spread I X)ᵀ f L

structure Laws : Prop where
  recipe (I J X : Type) [Fintype I] [Fintype J] [Fintype X] [DecidableEq X]
    (p A f) {L} (h : ∀ j i, ValuationType.v f (A j i) ≤ L) :
    Recipe (I := I) (J := J) (X := X) p A f L
  operator (I J : Type) [Fintype I] [Fintype J]
    (A : Matrix J I ℂ) (f : ValuationType) {L} (h : f.On A L) (j i) :
    f.v (A j i) ≤ L
  inverse (I J X : Type) [Fintype I] [Fintype J] [Fintype X]
    [DecidableEq J] [DecidableEq X]
    (p : Tablet X) (A : Matrix J I ℂ) (B : Matrix I J ℂ) (f : ValuationType) {L}
    (ha : ∀ j i, f.v (A j i) ≤ L)
    (hb : ∀ i j, f.v (B i j) ≤ L)
    (hab : A * B = 1) :
    ∃ h : Surj (mix X A), Swap ((copies I p).push (mix X A) h) (copies J p) f L
  parts (I : Type) [Fintype I] (T : I → Type) [∀ i, Fintype (T i)]
    (p f) {L} (hl : 1 ≤ L) : Parts T p f L
  weaves (I : Type) [Fintype I] [DecidableEq I]
    (T U : I → Type) [∀ i, Fintype (T i)] [∀ i, Fintype (U i)]
    [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (U i)]
    (p q f) {L} (hl : 1 ≤ L) : Weaves T p U q f L
  duplications (f) {L} (hl : 1 ≤ L) : Duplications f L

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Blend
