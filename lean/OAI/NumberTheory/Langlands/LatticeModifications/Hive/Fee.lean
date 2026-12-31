module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.CategoryTheory.Langlands.Reduction

/-!
# From place clash to some positive price gap

The kiosk here spends just the **pair** of worker leaves at reserve
index k on one badge b. Mixed price applies on these leaves as a unit.
Nominal prices: free on X (x=true), at least coupon height u on Y.
We allow u/2 slack on the free side (and output on at least 99%
of nominal mass).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive

open CategoryTheory.Langlands
open Rates Filter FieldSetup Scope Real

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes}

def bits (k : ℕ) : TrimBits := ⟨false, fun n => n == k⟩

/-- Site anchored as needed for the depth-u procedure. -/
structure Tethered {l : S.Scope p} {q : l.Quake} {o : Bool}
    (y : q.Site o) (J : Set (MGL.AutoSpace S.n F)) (n : ℕ) (d r : ℝ) : Prop where
  label : y.label ∈ J
  clear : y.plate.Clear n d
  shallow : y.plate.Shallow r

abbrev venue (l : S.Scope p) (a : S.QuakeShape) (tag : S.clock.Panel → StringTag p) :
    l.Quake :=
  ⟨a, tag⟩

variable [GenericKit.{0}] {K : LabelKit} {A : RateAtlas K}

def Charges (f : Fleet A p) (l : Bool → S.Scope p) (a : S.QuakeShape) (o : Bool)
    (t : S.clock.Color) (J : Set (MGL.AutoSpace S.n F)) (n : ℕ) (d r : ℝ)
    (k : ℕ) (c : Chip) (m : Micro) (u : ℝ) : Prop :=
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox A p C), f.has D →
  ∀ {I : Type} [Fintype I]
    (x : I → Bool) (tag : Bool → S.clock.Panel → StringTag p)
    (y : ∀ j, (venue (l (x j)) a (tag (x j))).Site o),
    (∀ j, Tethered (y j) J n (d*u) r) →
    ∀ score : I → ℝ,
    Pays u
      (fun j => genRed u (D.chip c (bits k) ((y j).songs t m) (score j)))
      (0.99 * m.tail^2)
      (fun j => if x j then 0 else u)
      (fun j => if x j then u/2 else u)
      (m.tail^2 * super m * (2*u))

def Fee (f : Fleet A p) (S : FieldSetup F) : Prop :=
  ∀ {l : Bool → S.Scope p} {a o i t}, Clash l a o i t →
    ∀ {J}, IsCompact J →
      ∀ n, ∀ d : ℝ, 0 < d → ∀ r, 0 < r →
        ∀ k c,
        ∃ δ > 0, ∀ᶠ m in comap Micro.M atTop,
          ∀ u ∈ Set.Ioo 0 δ, Charges f l a o t J n d r k c m u
