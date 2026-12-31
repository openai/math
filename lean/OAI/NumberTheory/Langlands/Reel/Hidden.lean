module

public import OAI.NumberTheory.Langlands.Reel.Film
public import OAI.NumberTheory.Langlands.Reel.Encoder
public import OAI.NumberTheory.Langlands.Reel.Phase

/-!
# Affine readings

P9 sw:P1, sr:s03. We state readings on one column at a time (apply
columnwise for the full hidden block). In SW there is no significance
to the labeling of hidden coordinates. In SR the three groups of
coordinates in order are A (horizontal), B (vertical), z.

`Span` tests recovery of a digit. Applying `D.W 1` as digit includes
the ramified coefficient case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open ArithmeticGeometry.Langlands MeasureTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (D : Hub)

/-- Coordinates in a hidden column. -/
abbrev HidIx (n m : ℕ) := Fin n ⊕ Fin n ⊕ Fin m

/-- A reading on a hidden column. -/
abbrev Read (n m k : ℕ) := Matrix (Fin n) (HidIx n m) (D.W k)

/-- Relative readings. -/
structure Hidden (n m : ℕ) where
  O (k : ℕ) : C.A k → Read D n m k

/-- Horizontal (`D_w`) and vertical (`C_v`) axis readings, indexed by
the **geometric** sheet Frobenius in `C.A k`. -/
structure Pair (n m k : ℕ) where
  hor : C.A k → Read D n m k
  ver : C.A k → Read D n m k

variable {C D} {n m k : ℕ}

namespace Hidden

/-- Splitting of the hidden column by some readings, on one digit. -/
def Span (P : Read D n m 1 → Prop) : Prop :=
  ∀ x : HidIx n m → D.W 1, (∀ R, P R → R.mulVec x = 0) → x = 0

variable (Y : C.Hidden D n m) (F : C.Film D) (τ : C.Tint D n)

/-- Tilde reading: using a frame from the other axis. -/
def tilde (k) (g : C.A k) : Read D n m k := τ.V k g⁻¹ * Y.O k g

/-- Exchange axes. No relabeling of hidden coordinates! -/
def opposite : C.Hidden D n m := ⟨fun k g => Y.tilde τ k g⁻¹⟩

/-- The recursion constant from readings at 1. -/
def kick (k) (f : C.A k) : Read D n m k :=
  Y.O k f - τ.V k f * Y.O k 1

/-- Basic reading rules. -/
structure Valid : Prop where
  zero (k g) : C.dye k g ≠ 1 → Y.O k g = 0
  surj (k g) : C.dye k g = 1 → ∃ B : Matrix (HidIx n m) (Fin n) (D.W k), Y.O k g * B = 1
  recur (k f g) : C.dye k f = 1 → C.dye k g = 1 →
    Y.O k (f * g) = τ.V k f * Y.O k g + Y.kick τ k f

/-- Additional pivot in the SR coordinates. -/
structure Pivot : Prop where
  hor (k g) : (Y.O k g).submatrix id Sum.inl = τ.V k g
  ver (k g) : (Y.O k g).submatrix id (Sum.inr ∘ Sum.inl) = 1

/-- Axis formula at p. -/
def Splits (p : Nat.Primes) (c : D.W k) (R : C.Pair D n m k) : Prop :=
  ∀ f : C.A k, IsConj (C.label k (C.phi k p))⁻¹ f →
    ∀ g : C.A k, C.dye k g = 1 →
      c • Y.O k g = R.ver (g * f * g⁻¹) + τ.V k g * R.hor f

/-- Enough realizable readings for a fixed finite family of colors.
Constants with either sign of label orientation come from `scalar` at 0.
For inverse readings, the minus twist is read once the label is inverted. -/
structure Palette (W : C.Encoder D.ℓ) (d top : ℕ) : Prop where
  scalar (k e) : e ≤ top → W.Realizes k (fun g => (F.omega k g).val ^ e)
  O (k e) : e ∈ Set.Icc d top → W.Realizes k (fun g => (F.omega k g).val ^ e • Y.O k g)
  O_inv (k e) : e ∈ Set.Icc d top → W.Realizes k (fun g => (F.omega k g).val ^ e • Y.O k g⁻¹)
  tilde (k e) : e ∈ Set.Icc d top → W.Realizes k (fun g => (F.omega k g).val ^ e • Y.tilde τ k g)
  tilde_inv (k e) : e ∈ Set.Icc d top → W.Realizes k (fun g => (F.omega k g).val ^ e • Y.tilde τ k g⁻¹)
  V (k e) : e ∈ Set.Icc d top → W.Realizes k (fun g => (F.omega k g).val ^ e • τ.V k g)
  V_inv (k e) : e ∈ Set.Icc d top → W.Realizes k (fun g => (F.omega k g).val ^ e • τ.V k g⁻¹)

end Hidden

/-- Axis pivots in SR. -/
structure Pair.Pivot (R : C.Pair D n m k) : Prop where
  hor_h (f) : (R.hor f).submatrix id Sum.inl = 1
  hor_v (f) : (R.hor f).submatrix id (Sum.inr ∘ Sum.inl) = 0
  ver_h (f) : (R.ver f).submatrix id Sum.inl = 0
  ver_v (f) : (R.ver f).submatrix id (Sum.inr ∘ Sum.inl) = 1

/-- SW digit recovery with positive probabilities. -/
def Hidden.Recovers (Y : C.Hidden D n m) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (k : ℕ) (h : 1 ≤ k),
      Hidden.Span fun R : Read D n m 1 => δ ≤ (haarProb (C.G k)).real
        {l | C.paint (C.tr k l) = 1 ∧ (Y.O k (C.label k l)⁻¹).map (Word.reduce h) = R}

/-- Geometric sheet Frobenius of an axis phase of label l. -/
def geom (C : Reel K) (k : ℕ) (p : Nat.Primes) (l : C.G k) : C.A k :=
  (C.label k (l * C.phi k p * l⁻¹))⁻¹

theorem record_flag {p : Nat.Primes} (w : Phase (C.G k) p) :
    C.record k (C.flag k w) = C.geom k p w.val.2 := rfl

/-- SR digit recovery from a pair, with positive probabilities on one axis
or the other. -/
def Pair.Recovers (R : C.Pair D n m k) (δ : ℝ) (p : Nat.Primes) : Prop :=
  ∀ h : 1 ≤ k, Hidden.Span fun r : Read D n m 1 =>
    δ ≤ (haarProb (C.G k)).real {l | (R.hor (C.geom k p l)).map (Word.reduce h) = r} ∨
    δ ≤ (haarProb (C.G k)).real {l | (R.ver (C.geom k p l)).map (Word.reduce h) = r}

end OAI.NumberTheory.Langlands.Reel
