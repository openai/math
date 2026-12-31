module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Stage
public import OAI.NumberTheory.Langlands.Heart
public import OAI.NumberTheory.Langlands.BiAF
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Final contact, product sensors, colors

Source part 2. We ask for the
product and sensors in the raw heart (before padding active-presence
and rank descent). The raw left factor doesn't need any compatibility
on tensors of more than two factors.

These are hypotheses for the contradiction; no conclusions here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep
open scoped Ac

/-- Color changes at a slot. Included can be a relocation of all old
supports after permutation. -/
structure Colors (Y : RatSlot) where
  Index : Type
  act : Index → (Y.Act ⥤ Y.Act)

/-- Product partner at the destination. -/
structure Partner (Y : RatSlot) (f : ℝ) where
  Left : Ac.{0}
  [abel : Abel Left]
  rank : Length Left ℝ
  op : BiAF Left ((Y.P I).heart f) ((Y.P I).heart f)
  /-- The payoff readings with a given cost. -/
  Good : (Y.Act → ℝ) → ℝ → Prop

attribute [instance] Partner.abel

/-- Rank compatibility of this product. -/
def Partner.Rectangular {Y : RatSlot} {f} (P : Partner Y f) : Prop :=
  ∀ A B, (Y.P I).sine f (P.op A B) = P.rank A * (Y.P I).sine f B

def δcube (n m : ℕ) : ℝ :=
  1 / ((2 : ℝ)^n * (1 + Real.log (m + 1 : ℝ)))

def atCorner {ι O : Type} [Fintype ι] (axis : ι → O → ℝ) (b : ι → Bool) (v : O) : ℝ :=
  ∑ j, (if b j then 1 else -1) * axis j v

/-- Agreement with all vertices tested along color transports.
`c` allows a price-to-extension norm cost. -/
def Vertices {Y : RatSlot} {f Addr} (P : Partner Y f) (h : Colors Y)
    (read : Addr → Y.Act → ℝ) (n : ℕ) (c : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ax : Addr → ι → Y.Act → ℝ),
    (∀ g j, P.Good (ax g j) (c * δcube n (Fintype.card ι))) ∧
    (∀ g b, P.Good (atCorner (ax g) b) c) ∧
    ∀ b, ∃ σ, ∀ g V, atCorner (ax g) b ((h.act σ).obj V) = read g V

def Coals₀ (X : RatSlot) := {U : X.Coef // X.Q.Icc 0 0 U}

/-- Factor the seed functor (on degree-zero coefficients) through
the product. `B` does not depend on color permutation. -/
structure Film {G : Grid} {X Y : RatSlot} (E : Edge G X Y 0) {f}
    (P : Partner Y f) (h : Colors Y) where
  B : (Y.P I).heart f
  A : h.Index → Coals₀ X → P.Left
  iso (σ U) : (P.op (A σ U) B).1 ≅ (h.act σ).obj (E.L.obj U.val)

variable {G : Grid} {X Y : RatSlot} {f : ℝ} {P : Partner Y f} {h : Colors Y}
variable {E : Edge G X Y 0}

def Film.Local (F : Film E P h) : Prop :=
  ∀ σ (U V : Coals₀ X) (g : U.val ⟶ V.val), ∃ a : Mor (F.A σ U) (F.A σ V),
    (F.iso σ U).hom ≫ (h.act σ).map (E.L.map g) =
      (P.op.map a (aid _)).unheart ≫ (F.iso σ V).hom

/-- Through two raw cells. Consequences of an approximate
nonpositive resolution: after both functors, two-step right
exactness in the heart to small rank (after lens we only ask
at rightmost). -/
def TwoCells (E : Edge G X Y 0) (f η : ℝ) (U V₀ V₁ : X.Act) : Prop :=
  let Q := Y.P I; let Γ := lens G X 0
  ∃ (v : V₁ ⟶ V₀) (u : V₀ ⟶ U), v ≫ u = 0 ∧
    Q.r f (E.S.obj V₀) ≤ Q.rk f (E.S.map v) + Q.rk f (E.S.map u) + η ∧
    Q.r f (E.S.obj U) ≤ Q.rk f (E.S.map u) + η ∧
    X.Q.r (-1/2) (Γ.obj U) ≤ X.Q.rk (-1/2) (Γ.map u) + η

/-- Raw family predicate; mask whitelist. -/
structure Ore (E : Edge G X Y 0) where
  raw : Set X.Act → Prop
  masks : Set (E.S ⟶ E.S)

def Cooled (G : Grid) (X : RatSlot) (V : X.Act) : Prop :=
  X.Q.Icc 0 0 ((lens G X 0).obj V)

def Incoming (E : Edge G X Y 0) (f : ℝ) (V : X.Act) (masks : Finset (E.S ⟶ E.S)) (η : ℝ) :
    Prop :=
  let Q := Y.P I
  ∀ (W : Q.heart f) (u : E.S.obj V ⟶ W.1),
    (∀ m ∈ masks, E.β.app V ≫ m.app V ≫ u = 0) → Q.rk f u ≤ η

/-- Portable-positive families admit approximate resolution by raw
families. Incoming jointly epimorphic on raw families. -/
structure Resolves (O : Ore E) (f : ℝ) (rx : Carry X) : Prop where
  pure {B} : O.raw B → ∀ V ∈ B, Cooled G X V ∧ (Y.P I).Ioc f (f+1) (E.S.obj V)
  bound {B} : O.raw B → ∃ c : ℝ, ∀ V ∈ B, X.Q.mass ((lens G X 0).obj V) ≤ c
  covers {B} : rx B → (∀ V ∈ B, Dry G X V) →
    ∀ η : ℝ, 0 < η → ∃ B₀ B₁, O.raw B₀ ∧ O.raw B₁ ∧
      ∀ U ∈ B, ∃ V₀ ∈ B₀, ∃ V₁ ∈ B₁, TwoCells E f η U V₀ V₁
  incoming {B} : O.raw B → ∀ η : ℝ, 0 < η →
    ∃ masks : Finset (E.S ⟶ E.S), (masks : Set _) ⊆ O.masks ∧
      ∀ V ∈ B, Incoming E f V masks η

/-- Tests by a sign on the output tags. -/
def Tests {C D : TriCat.{0}} {S : C ⥤ D} (T : Tags S) (m : S ⟶ S) : Prop :=
  m = 𝟙 S ∨ ∃ b : T.Tag → Bool,
    ∀ V, m.app V = ∑ j, if b j then (T.tap j).app V else -(T.tap j).app V

/-- A layout for a product sensor (can be an aggregate).
One right local arrow and an orthogonal family reading labels off
its output. -/
structure Layout {T : Ac.{0}} (B : T) where
  Λ : Type
  [fin : Fintype Λ]
  D : T
  r : Mor B D
  e : Λ → Mor D D

attribute [instance] Layout.fin

def Layout.Valid {T : Ac.{0}} {B : T} (W : Layout B) (k : ℕ) : Prop :=
  Fintype.card W.Λ ≤ 2 ^ k ∧
  (∀ i, W.e i ≫ₐ W.e i = W.e i) ∧
  (∀ i j, i ≠ j → W.e i ≫ₐ W.e j = 0)

/-- Sensor rank test: the reading of a combination of masked raw
sources predicts the ranks to within small error. Uses the fixed
right local arrow and arbitrary left maps according to the label.
The left maps can vary across the requests. -/
def Sees (F : Film E P h) (W : Layout F.B)
    {V : X.Act} (pos : Cooled G X V) (σ : h.Index)
    (tests : (E.S ⟶ E.S) → Prop) (η c : ℝ) : Prop :=
  let Q := Y.P I; let R := h.act σ; let U : Coals₀ X := ⟨_, pos⟩
  ∀ (ι : Type) [Fintype ι] (m : ι → (E.S ⟶ E.S)), (∀ i, tests (m i)) →
    ∃ (C : P.Left) (l : ι → W.Λ → Mor (F.A σ U) C), P.rank C ≤ c ∧
      ∀ (Z : Y.Act) (g : ι → (Z ⟶ (P.op (F.A σ U) F.B).1)),
        |Q.rk f (∑ i, g i ≫ (F.iso σ U).hom ≫ R.map (E.β.app V ≫ (m i).app V)) -
          Q.rk f (∑ i, g i ≫ (∑ j, P.op.map (l i j) (W.r ≫ₐ W.e j)).unheart)| ≤ η

/-- Plenty for O(log n) bits. -/
def bits (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n)

/-- Product sensors available uniformly on each raw family, given any
prescribed finite list of masks in addition to the tags. Cost chosen
before trial. Layout independent of color permutation. -/
def Cameras (O : Ore E) (F : Film E P h)
    (tags : ℕ → Tags E.S) (n : ℕ → ℕ) : Prop :=
  ∀ B, O.raw B → ∀ masks : Finset (E.S ⟶ E.S), (masks : Set _) ⊆ O.masks →
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, ∀ᶠ t in atTop, ∀ V ∈ B, ∃ W : Layout F.B,
    W.Valid (bits (n t)) ∧ ((Y.P I).sine f W.D ≤ c) ∧
    ∃ pos : Cooled G X V, ∀ σ,
      Sees F W pos σ (fun m => m ∈ masks ∨ Tests (tags t) m) η c

variable {R : Route}

abbrev Route.LastEdge (R : Route) := Edge R.G (R.X 1) (R.X 0) 0

/-- The scenario's source hypotheses at the final edge. -/
def Finale (s : Show R) (P : Partner (R.X 0) R.f) (h : Colors (R.X 0)) (c C : ℝ) : Prop :=
  let Q := (R.X 0).P I
  P.Rectangular ∧
  (∀ σ, Q.Display Q (h.act σ)) ∧
  0 < c ∧
  (∀ᶠ t in atTop, Vertices P h (s.read t 0) (s.n t) c) ∧
  ∀ δ : ℝ, 0 < δ → ∃ (E : R.LastEdge) (O : Ore E) (F : Film E P h) (tags : ℕ → Tags E.S),
    Runs R 0 E C δ ∧ F.Local ∧
    (∀ᶠ t in atTop, Released s 0 (tags t) δ t) ∧
    Resolves O R.f (R.carry 1) ∧ Cameras O F tags s.n

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
