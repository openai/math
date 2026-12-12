module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Transport
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Comparison

/-!
# Requiring comparison even just at pinned levels

For *Arithmetic estimates* §§6–7. To deduce comparison in the
formalized Screen sense, it suffices to have comparison for
measurements already fully transportable over the data field.
Closely following the syntax of SchwarzBounds.Comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open SchwarzBounds HodgeBounds FlagInterpolation MarkedSystems Matrix LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter
open scoped Alphabet

variable [Digit] {H : Hall} {J I : Type} [Fintype I] [DecidableEq I] {S : Scale ℕ}

abbrev SingleFactorTable (S : Scale ℕ) (I : Type) [Fintype I] :=
  Table S (fun _ : Unit => I)

/-- The M1 bill paid for any fixed finite tuple of coordinates. -/
def Paid (k : LogScale S.U) (α : ℝ) (b : ℕ → MarkedOrbitBranch H J) : Prop :=
  ∀ {τ : Type} [Fintype τ] (g : τ → H.A),
    ∀ᶠ n in S.U,
      1 + Arith.affineHeight (fun i => (b n).pt (g i)) + Real.log (k.height n) ≤
        (b n).leaf.δ * (k.height n)^α

/-- Over the data field, even the whole transport on this band
is pinned at source. -/
def PinnedOnRegion (V : Screen H I) (b : MarkedOrbitBranch H J) (r : Region) : Prop :=
  Pins b.x _ ((GeneralLinearGroup.map (PadicInt.toZModPow r.len)).comp V.ρ) b.leaf.D

/-- See SchwarzBounds.ScalarFaces. Readings on bands pinned over
the data field. -/
inductive BasicPinnedSet (V : Screen H I) (b : ℕ → MarkedOrbitBranch H J) : (X : ℕ → Type) →
    [∀ n, Alphabet (X n)] → [∀ n, AddCommGroup (X n)] → [S.Narrow X] →
    (∀ t : SingleFactorTable S I, t.C.Obj X) → Prop where
| cold {X : ℕ → Type} [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)] [S.Narrow X] :
    Few S X → BasicPinnedSet V b X (fun _ => ⊥)
| hot {X : ℕ → Type} [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)] [S.Narrow X] :
    Few S X → BasicPinnedSet V b X (fun _ => ⊤)
| read {K : ℕ → Region} [S.Brief K] {l r : ℝ} :
    S.Box K l r → (∀ n, PinnedOnRegion V (b n) (K n)) →
      BasicPinnedSet V b _ (fun t => t.read () K)

/-- See SchwarzBounds.Measurement. -/
inductive PinnedSizeQuery (V : Screen H I) (b : ℕ → MarkedOrbitBranch H J) : (SingleFactorTable S I → ℝ) → Prop where
| size {X : ℕ → Type} [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)] [S.Narrow X]
    {a : ∀ t : SingleFactorTable S I, t.C.Obj X} :
    DigitWindows.PP Table.C (BasicPinnedSet V b) a → PinnedSizeQuery V b (fun t => t.C.size (a t))

variable [Arena.Facts]

def PinnedComparison (η : ℝ → ℝ) (V : Screen H I) : Prop :=
  ∀ᶠ N in atTop,
    ∀ {S : Scale ℕ} {k : LogScale S.U}, ArithmeticScale S k →
    ∀ {J : Type} [Finite J] [Nonempty J] {α lo hi : ℝ} {b : ℕ → MarkedOrbitBranch H J},
    Window α lo hi → Paid k α b → MarkedOrbitBranch.Clusters S.U b →
    ∀ {D : Type} [Finite D] (q : D → SingleFactorTable S I → ℝ), (∀ d, PinnedSizeQuery V b (q d)) →
    ∃ A : Answer S k N (fun n => (b n).leaf),
      Accord (ComparisonCondition.floor η) lo hi q A (fun j _ => V.score S b (A.pick j))

def UniquePinned (V : Screen H I) : Prop :=
  ∀ {J : Type} {S : Scale ℕ} {b : ℕ → MarkedOrbitBranch H J} {k : LogScale S.U} {N : ℕ} (t : Tint S k N)
    {q : SingleFactorTable S I → ℝ}, PinnedSizeQuery V b q →
  ∀ {j} (p p' : ∀ n, Pick (b n).leaf j), (∀ n, (p n).site = (p' n).site) →
  q (t.table (fun _ => V.score S b p)) = q (t.table (fun _ => V.score S b p'))

def PinComparison : Prop :=
  ∀ [Digit] [Arena.Facts] {H : Hall} {I : Type} [Fintype I] [DecidableEq I]
    (V : Screen H I), UniquePinned V ∧
      (Continuous V.ρ → ∀ η, PinnedComparison η V ↔ V.Compares (ComparisonCondition.floor η))

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
