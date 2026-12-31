module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxUpper
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxLight
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook

/-!
# Selling a whole season

Hypotheses on the archives and on words are stated separately.
This file only expresses the service bought.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open FieldSetup MGL Filter

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I}

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [Serre.Available.{u}]

structure BoxOffice (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    (r : Station I l y) (v : Viewport U) where
  aerial : Badges → Aerial C
  split {A B D} : CatWords A B D →
    Aerial.Sends (aerial A) (aerial B) (aerial D)
  valid : Badges → Prop
  surface (A) (h : valid A) : Surface (U.Sky (r.poses A)) ((aerial A).Pic v)

/-- Rack coding. -/
def Era.depot {venues : I → Venue l y} (E : Era venues Z J) : Depot J where
  racks j := (E.batch j).ι

open Crystal

def Crystal.Tunes (T : Set Tolerance) :=
  ∀ ε : ℝ, 0 < ε → ∃ t ∈ T, t.ε ≤ ε

namespace BoxOffice

variable {r : Station I l y} {v : Viewport U}
  (O : BoxOffice C r v)
  (E : Era r.v Z J) (V : UFrame J)

local notation "D" => Fintype.card (S.Pegboard Z)

abbrev rectangles (z : S.Pegboard Z → ℝ) (A) (h : O.valid A) :
    Rectangles E.depot v (O.aerial A) :=
  E.rectangle r A v (O.surface A h) z

/-- Fast side used in frame criterion. -/
def Dominates (r : Station I l y) (U : UFrame I) (Z : Finset ℕ) (A parent : Badges) :=
  ∀ k : Z, ∃ f, r.Fast U parent k f ∧ f ∈ A

/-- Different fastest chip on slow side of each split. -/
def Diverse (r : Station I l y) (U : UFrame I) (Z : Finset ℕ)
    {n : Type} (B : n → Badges) :=
  ∀ k : Z, ∃ f : n → Badge, Function.Injective f ∧ ∀ i, r.Fast U (B i) k (f i)

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

/-- Season offer.

`ok` goes in the domain of `window`; it should include validity.
`T` is the dimension-only list of admissible tolerances. -/
structure Fair (ω : ℝ) (z : S.Pegboard Z → ℝ) (T : Set Tolerance) (ok : Badges → Prop) where
  window (A) (h : ok A) : BoxWindow V E.depot v (O.aerial A) D
  density (A) (h : ok A) :
    (window A h).density = r.s0.sigma A * ω / ∏ i, z i
  welcome (A) (h : ok A) (hv : O.valid A) :
    (window A h).Welcome (O.rectangles E z A hv)
  pair {A B G} (a : ok A) (b : ok B) (c : ok G) (h : CatWords A B G) :
    (window A a).Pair (window B b) (window G c) ((O.split h).outer V)
  bank {n : Type} [Fintype n] [Nonempty n] {A B : n → Badges} {G}
      (a : ∀ i, ok (A i)) (b : ∀ i, ok (B i)) (c : ok G)
      (h : ∀ i, CatWords (A i) (B i) G)
      (fast : ∀ i, Dominates r U Z (A i) G) (slow : Diverse r U Z B)
      (t : Tolerance) (ht : t ∈ T) :
    BoxWindow.Bank (S.Pegboard Z) (fun i => window (A i) (a i))
      (fun i => window (B i) (b i)) (window G c)
      (fun i => (O.split (h i)).outer V) t
  light : BoxLight (S.Pegboard Z)
  photos (A) (h : ok A) : BoxWindow.Photos light (window A h)
  snap {A B G} (a : ok A) (b : ok B) (c : ok G) (h : CatWords A B G)
      (fast : Dominates r U Z A G) :
    BoxWindow.Snap T (photos A a) (photos B b) (photos G c) ((O.split h).outer V)

end BoxOffice

end OAI.NumberTheory.Langlands.LatticeModifications
