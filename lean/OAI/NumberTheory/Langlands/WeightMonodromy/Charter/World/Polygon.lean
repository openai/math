module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Charter: statement of Hodge bounds and equality (C)

Entries numbered **from zero** here. Sequences used on [0,n) only.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World

set_option autoImplicit false

def entry (s : Multiset ℝ) (i : ℕ) : ℝ :=
  (s.sort (· ≤ ·)).getD i 0

def height (L : ℕ → ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, L i

def Majorized (n : ℕ) (L H : ℕ → ℝ) : Prop :=
  (∀ k ≤ n, height H k ≤ height L k) ∧ height H n = height L n

def spread (n : ℕ) (S : ℕ → ℝ) (i : ℕ) :=
  S i - S (n-1-i)

def Contacts (n : ℕ) (L H : ℕ → ℝ) : Set ℕ :=
  {k | k ≤ n ∧ (k = 0 ∨ k = n ∨ L (k-1) < L k) ∧ height H k = height L k}

abbrev Qbar := AlgClosure ℚ

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]

section
variable (w : World p F) (X : GaloisRep p F) (v : FinPlace F)
variable (ι : Qbar →+* QpBar p) (γ : Qbar →+* ℂ) (P : AbsoluteValue Qbar ℝ)

def Normalized (v : FinPlace F) (P : AbsoluteValue Qbar ℝ) : Prop :=
  letI : Fact v.p.val.Prime := ⟨v.p.property⟩
  ∀ x : ℚ, P x = ‖(x : ℚ_[v.p.val])‖

def fiber : Set (F →+* Qbar) :=
  {τ | ∀ x, P (τ x) = ‖(w.s v).inc x‖}

def Hentry (τ : F →+* Qbar) :=
  entry ((w.ht X (ι.comp τ)).map Int.cast)

def localMean (i : ℕ) : ℝ :=
  (∑ᶠ τ : w.fiber v P, w.Hentry X ι τ i) / Nat.card (w.fiber v P)

def expo (x : QpBar p) : ℝ :=
  Real.log ‖γ (Function.invFun ι x)‖ / Real.log v.q

def slope (x : QpBar p) : ℝ :=
  -Real.log (P (Function.invFun ι x)) / Real.log v.q

/-- Upper eigenspaces for a cut at k (after the first k entries). -/
def upper (g : (w.s v).W) (L : ℕ → ℝ) (k : ℕ) :=
  ⨆ x, ⨆ (_ : x ∈ (w.D X v).r.roots g ∧ (k = 0 ∨ L (k-1) < expo v ι γ x)),
    Module.End.maxGenEigenspace ((w.D X v).r.ρ g) x

def wdImage (T : (w.loc X v).Subrep) : Submodule (QpBar p) (w.D X v).r :=
  let inc : ((w.loc X v).sub T).Hom (w.loc X v) :=
    ⟨T.toSubmodule.subtype, fun _ => rfl⟩
  LinearMap.range ((w.view v).fmap inc)

/-- The slope bounds. S works simultaneously for all Frobenius lifts. -/
def SlopeBounds (G : ℕ → ℝ) : Prop :=
  0 < Nat.card (w.fiber v P) ∧
  ∃ S : ℕ → ℝ,
    (∀ g, (w.s v).deg g = 1 → ∀ i < X.dim,
      S i = entry (((w.D X v).r.roots g).map (slope v ι P)) i) ∧
    Majorized X.dim S (w.localMean X v ι P) ∧
    Majorized X.dim G (spread X.dim S) ∧
    Majorized X.dim (spread X.dim S) (spread X.dim (w.localMean X v ι P))

end

structure Chart (w : World p F) (X : GaloisRep p F) (v : FinPlace F) where
  H : ℕ → ℝ
  L : ℕ → ℝ
  G : ℕ → ℝ
  roots (g) : (w.s v).deg g = 1 →
    ((w.D X v).r.roots g).card = X.dim ∧
      ∀ x ∈ (w.D X v).r.roots g, x ≠ 0 ∧ ∀ ι : Qbar →+* QpBar p, x ∈ Set.range ι
  mean (ι) : ∀ i < X.dim,
    H i = (∑ᶠ τ, w.Hentry X ι τ i) / Module.finrank ℚ F
  complex (ι γ g) : (w.s v).deg g = 1 → ∀ i < X.dim,
    L i = entry (((w.D X v).r.roots g).map (expo v ι γ)) i
  grades : ∀ i < X.dim, ∃ j : ℤ, G i = j ∧
    IsLeast {a | i < Module.finrank (QpBar p) (w.M X v a)} j
  slopes (ι P) : Normalized v P → w.SlopeBounds X v ι P G
  bound : Majorized X.dim L H

  -- Flag indexed by contacts at strict breaks (with endpoints).
  step : Contacts X.dim L H → (w.loc X v).Subrep
  flag : Antitone step
  dim (k) : ((w.loc X v).sub (step k)).dim = X.dim - k.val
  canonical (ι γ g) : (w.s v).deg g = 1 →
    ∀ k T, T = step k ↔ w.wdImage X v T = w.upper X v ι γ g L k.val
  pure {a} : w.OneWeight X a →
    ∀ k, ∃ j, w.wdImage X v (step k) = w.M X v j
  covers {a} : w.OneWeight X a → (∀ i < X.dim, L i = H i) →
    ∀ j, ∃ k, w.wdImage X v (step k) = w.M X v j

structure HodgeBounds (w : World p F) : Prop where
  embeddings : Nonempty (Qbar →+* QpBar p) ∧ Nonempty (Qbar →+* ℂ)
  labels (ι : Qbar →+* QpBar p) : Function.Bijective (fun τ : F →+* Qbar => ι.comp τ)
  valuation (v : FinPlace F) : ∃ P, Normalized v P
  charts {X} : w.Geometric X → 0 < X.dim → ∀ v, Nonempty (w.Chart X v)

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World
