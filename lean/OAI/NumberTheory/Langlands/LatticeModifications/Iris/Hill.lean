module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Country
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeScene
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.Jordan

/-!
# One-slot geometry for visibility

The geometry underlying the countries of the application.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

structure Hill (l : S.Scope p) where
  q : l.Quake
  n : Neutral l.perm (q.profile false).word
  w : (q.shape.one false n).Depths

namespace Hill

variable (h : Hill l)

abbrev Site := h.q.Pair
abbrev shape := h.q.shape.one false h.n
abbrev scene := h.q.scene false h.n
abbrev strings (x : h.Site) : h.scene.Strings := fun _ => x.string false
abbrev label (x : h.Site) : (l.setting Unit).D := fun _ => x.label

abbrev Cell (S : FieldSetup F) := Jordan (Offset.Haar S.n F S.b)

/-- Contact predicate. -/
def Hit (c : Cell S) (t : ℝ) (z : h.Site × h.Site) : Prop :=
  (∃ g ∈ c, z.2.label = (Offset.adel g)⁻¹ • z.1.label) ∧
    h.scene.Near (t • h.w) (h.strings z.1) (h.strings z.2)

/-- Dominance criterion (in a pair). Only the second slot is adjusted. -/
def Beats (f g : Fee (h.Site × h.Site)) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∃ K : Set l.J, IsCompact K ∧
    ∀ x y : h.Site, x.Tier n → y.Tier n →
      ∃ j ∈ K, ∃ v,
        let z := y.window (1,j,v)
        z.Tier m ∧ g (x,y) ≤ f (x,z)

abbrev Well := Basin (l.setting Unit) h.shape

def well (b : h.Well) : Fee h.Site := fun z =>
  b.height (h.strings z) (h.label z)

def endpoint (b : h.Well) (a : ℝ) : Fee h.Site :=
  badge (a*b.cap) fun z => b.Hit (h.strings z) (h.label z) b.cap

/-- Pairs of fees where paying the first one should imply paying the second
one by interpolation (well endpoint, well height). Only wells at the given
centers, up to a cap bound, are requested. -/
def Pledge (centers : Set h.shape.Coast) (r : ℝ) (f g : Fee h.Site) : Prop :=
  ∃ b : h.Well, b.Valid ∧ b.y ∈ centers ∧ b.w = h.w ∧ b.cap ≤ r ∧
    ∃ a : ℝ, 0 ≤ a ∧ f = h.endpoint b a ∧ g = a • h.well b

open scoped Matrix.Norms.Operator

def Narrow (δ : ℝ) (c : Cell S) : Prop :=
  ∀ g ∈ c, ∀ w ∈ c, ‖(S.offsetW (g*w⁻¹)).val - 1‖ ≤ δ

/-- Cusp loss bound. -/
def Spoil (C γ : ℝ) (c : Cell S) (ε : ℝ) : Prop :=
  ∃ δ > (0:ℝ), Narrow δ c ∧ C * δ^γ ≤ ε

end Hill

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
