module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Core
public import OAI.NumberTheory.Langlands.Price.Integral
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.ReseedAPI

/-!
# Resolution and recording (papers 4,5): scenario

In this file we specify a sweepable source of disagreement witnesses.

* A `Route` specifies the slots/prices and motions we have available,
  **not** yet a choice of tolerances or contact apertures.
* `Show` is a sequence of disagreement trials on such a route.
* `Program` hypotheses will let us run two sweeps.
  Final edge and cube data added separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open ArithmeticShtukas

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

/-- The long sweep attaches through degree -1. The short sweep prepares
at step with label index `d + 4`, attaches at index `d + 3`, ..., and ends
at index `0` (degree zero). `turn` is the gap index where they meet,
immediately before the short prefix. -/
def turn (G : Grid) : ℕ := G.d + 5

/-- Gap index before both sweeps. Long: prep plus `d+5` attachments. -/
def dawn (G : Grid) : ℕ := turn G + (G.d + 6)

/-- Two useful phase markers for positive terms. In particular
for gap index one (before final step). -/
def Dry (G : Grid) (X : RatSlot) (V : X.Act) : Prop :=
  (X.P I).Icc (-1/32) (1/32) V ∧
  (X.P (G.gap 1)).Icc (-1/32) (1/32) V

/-- Evaluation at the width label at step `n`. -/
abbrev lens (G : Grid) (X : RatSlot) (n : ℕ) := X.Γ (G.label n)

/-- Evaluation losses for gap prices on either side.
Needed left at index 0 for the last edge and all long terms; right for
the last edge from index 1, and short labels `n` from the `turn` gap.
Needn't have the whole Slot.Budget; other prices may be arbitrary. -/
structure LensLaw (G : Grid) (X : RatSlot) : Prop where
  integral : X.Q.IsIntegral
  split {p A B} : X.Q.Low p A → X.Q.High p B → ∀ f : A ⟶ B, f = 0
  exact (n) : TriCat.Exact (lens G X n)
  mass (n j) : ∃ C : ℝ, 0 < C ∧ ∀ V,
    X.Q.mass ((lens G X n).obj V) ≤ C * (X.P (G.gap j)).mass V
  low (n) {p V} : (X.P I).Low p V →
    X.Q.Low (p + 1/16) ((lens G X n).obj V)
  ge {n j} : n < j → ∀ {p V}, (X.P (G.gap j)).Ge p V →
    X.Q.Ge (p - 1/16) ((lens G X n).obj V)

/-- A portability predicate marks families we can afford, for obtaining
uniform raw presentations later. -/
abbrev Carry (X : RatSlot) := Set X.Act → Prop

/-- Specifies the practical data of the two-sweep setting. -/
structure Route where
  G : Grid
  X : ℕ → RatSlot
  port (n : ℕ) : Port (X n)
  carry (n : ℕ) : Carry (X n)
  Addr : Type
  /-- Optional compact reserve for labels at each gap. -/
  live : ℕ → Addr → Prop
  /-- Floor for the prefixes. -/
  base : ℝ
  base_low : -3/4 ≤ base
  base_high : base ≤ -1/4

def Route.f (R : Route) : ℝ := R.base + 1/32

/-- Sequence of trials on a common route. -/
structure Show (R : Route) where
  /-- Trial size index. -/
  n : ℕ → ℕ
  φ : ℕ → ℝ
  read : ℕ → (i : ℕ) → R.Addr → (R.X i).Act → ℝ

variable {R : Route}

structure Signals (s : Show R) : Prop where
  tends : Tendsto s.n atTop atTop
  low (t) : R.base + 1/4 ≤ s.φ t
  high (t) : s.φ t ≤ R.base + 3/4
  charge (t i g) : IsCharge (s.read t i g)
  unit (t i g V) : |s.read t i g V| ≤ ((R.X i).P I).mass V
  start : let k := dawn R.G; let P := (R.X k).P I
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∃ g V, R.live k g ∧
      P.Icc (s.φ t - ε) (s.φ t + ε) V ∧
      1/2 ≤ P.mass V ∧ P.mass V ≤ 1 ∧
      P.mass V - s.read t k g V ≤ ε

/-- Labels obtained by splitting a functor. -/
structure Tags {C D : TriCat.{0}} (F : C ⥤ D) where
  Tag : Type
  [finite : Fintype Tag]
  tap : Tag → (F ⟶ F)

attribute [instance] Tags.finite

/-- A splitting. -/
structure Pack {C : TriCat.{0}} (V : C) (J : Type) [Fintype J] where
  obj : J → C
  incl (j) : obj j ⟶ V
  proj (j) : V ⟶ obj j
  same (j) : incl j ≫ proj j = 𝟙 _
  diff {j k} : j ≠ k → incl j ≫ proj k = 0
  total : ∑ j, proj j ≫ incl j = 𝟙 _

/-- Every live input splits into offset summands retaining the reading. -/
def Released (s : Show R) (i : ℕ)
    {F : (R.X (i+1)).Act ⥤ (R.X i).Act} (T : Tags F) (δ : ℝ) (t : ℕ) : Prop :=
  ∀ V g, R.live (i+1) g → ∃ p : Pack (F.obj V) T.Tag, ∃ h : T.Tag → R.Addr,
    (∀ j, p.proj j ≫ p.incl j = (T.tap j).app V) ∧
    (∀ j, R.live i (h j)) ∧
    s.read t (i+1) g V - δ * ((R.X (i+1)).P I).mass V ≤
      ∑ j, s.read t i (h j) (p.obj j)

/-- Motion estimates at the gap prices, and portability. -/
structure Glove (G : Grid) {X Y : RatSlot}
    (rx : Carry X) (ry : Carry Y) (F : X.Act ⥤ Y.Act) (δ : ℝ) : Prop where
  phase (j : ℕ) : j ≤ dawn G →
    (X.P (G.gap j)).Sends (Y.P (G.gap j)) F δ
  mass (j : ℕ) : j ≤ dawn G → ∀ V,
    (Y.P (G.gap j)).mass (F.obj V) ≤ (1+δ) * (X.P (G.gap j)).mass V
  carry (B) : rx B → ry (F.obj '' B)

/-- Regular edge. -/
structure Edge (G : Grid) (X Y : RatSlot) (i : ℕ) where
  S : X.Act ⥤ Y.Act
  L : X.Coef ⥤ Y.Act
  β : (lens G X i ⋙ L) ⟶ S

def Coals (X : RatSlot) (c : ℝ) : Set X.Coef :=
  {A | X.Q.Icc 0 0 A ∧ X.Q.mass A ≤ c}

/-- Conditions on an edge as needed for the sweep. The cost D can
depend on this choice of edge; C must be uniform. -/
structure Runs (R : Route) (i : ℕ)
    (E : Edge R.G (R.X (i+1)) (R.X i) i) (C δ : ℝ) : Prop where
  exactS : TriCat.Exact E.S
  exactL : TriCat.Exact E.L
  glove : Glove R.G (R.carry (i+1)) (R.carry i) E.S δ
  seed (j : ℕ) : j ≤ i →
    (R.X (i+1)).Q.Sends ((R.X i).P (R.G.gap j)) E.L (1/1024)
  carry (c : ℝ) : R.carry i (E.L.obj '' Coals _ c)
  cost : ∃ D : ℝ, 0 < D ∧
    Advance R.G i (R.port (i+1)) (R.port i) C D δ E.β ∧
    ∀ V, ((R.X i).P I).mass (E.L.obj V) ≤ D * (R.X (i+1)).Q.mass V

def bowMiss (X : RatSlot) (a : Bow X.Act) (p : ℝ) (V : X.Act) : ℝ :=
  (X.P I).r p (a.T.obj V) - (X.P I).rk p (a.β.app V)

/-- Conditions for the prefix and preparation. -/
structure Prepares (s : Show R) (i k : ℕ) (a : Bow (R.X (i+1)).Act)
    (S : (R.X (i+1)).Act ⥤ (R.X i).Act) (C δ : ℝ) : Prop where
  exact : TriCat.Exact S
  gloveS : Glove R.G (R.carry (i+1)) (R.carry i) S δ
  gloveT : Glove R.G (R.carry (i+1)) (R.carry (i+1)) a.T δ
  cost : ∃ D : ℝ, 0 < D ∧ Launch R.G i (R.port i) C D S (bowMiss _ a)
  source : let P := (R.X (i+1)).P I; P.Sends P a.A 0
  charge : let P := (R.X (i+1)).P I; ∀ V, ‖P.Z (a.T.obj V)-P.Z V‖ ≤ δ * P.mass V
  quick : ∀ᶠ t in atTop, ∀ g, R.live (i+1) g →
    Detect.Signal.Quick ((R.X (i+1)).P I) a δ C k (s.read t (i+1) g)

/-- Two sweeps possible at arbitrary accuracies, excluding last step. -/
structure Program (s : Show R) (C : ℝ) : Prop where
  large : 16 ≤ C
  law (i) : i ≤ dawn R.G → LensLaw R.G (R.X i)
  run (i) : 0 < i → i < dawn R.G → ∀ δ, 0 < δ →
    ∃ E, Runs R i E C δ ∧ ∀ᶠ t in atTop, ∃ T : Tags E.S, Released s i T δ t
  prep (i k) : (i+1=turn R.G ∨ i+1=dawn R.G) → 0 < k → ∀ δ, 0 < δ →
    ∃ a S, Prepares s i k a S C δ ∧ ∀ᶠ t in atTop, ∃ T : Tags S, Released s i T δ t

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
