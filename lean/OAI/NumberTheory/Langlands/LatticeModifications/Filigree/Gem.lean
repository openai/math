module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Sundial
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier

/-!
Static stencil interface for horizontal clearance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Wall MGL FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

abbrev beta (g : Rise l Unit) : g.Tags := fun _ _ => Coil.beta p
abbrev peak (g : Rise l Unit) : l.Quake := g.quake (beta g) ()
abbrev stage (g : Rise l Unit) := g.scene g.base (beta g)

/-- Only mint strings as arithmetic centers. The certificate carries ALL needed
geometry for the arithmetic clearance argument; in particular label locality
is explicit and quantitative. The indexing type can be chosen without reference
to a particular split prime. -/
structure Gem (g : Rise l Unit) (M : Type) where
  base : (g.shape g.base).Center
  pose (m : M) : (peak g).String false
  foot (m : M) : l.geometry.Foot

namespace Gem

variable {M : Type} {g : Rise l Unit} (a : Gem g M)

abbrev blot (m : M) (w : S.clock.Panel → ℝ) : Blot S := ⟨w, (a.foot m).mask, (a.foot m).base⟩
abbrev trace (m) := (a.blot m 1).trace

abbrev flicker := a.base.Flicker (stage g) (Coil.beta p) (fun _ => rfl)
abbrev paradigm := a.base.Paradigm (stage g) (Coil.beta p) (fun _ => rfl)
abbrev ball (m) (D : ℝ) := (stage g).ball (fun _ => a.pose m) D

variable (toll : ℝ → (peak g).Pair → ℝ)

/-- Upper endpoint detection. -/
def Pays : Prop :=
  ∀ (m : M) ⦃D : ℝ⦄, 0 < D → ∀ x : (peak g).Pair,
    x.label ∈ a.trace m → (fun _ => x.string false) ∈ a.ball m D → D ≤ toll D x

/-- A finite set of residues suffices, shared across plaques. -/
def Lit (Y : Set (l.RootDay (g.y ()))) : Prop :=
  ∀ m : M, ∃ y ∈ Y, (a.blot m 1).Reads y ∧
    ∃ d > 0, Tags.String.Synch d y (a.pose m)

/-- At a frame minimizing the label charge, paradigm stays bounded and
finite stencil earns every positive bit of the charge. -/
structure Beam (N : ℕ) (x : (peak g).Pair) (D τ : ℝ)
    (V : Set M) (B ε : ℝ) : Prop where
  paradigm : a.paradigm (fun _ => x.string false)
  bound (z : (peak g).Pair) : z.label = x.label →
    a.paradigm (fun _ => z.string false) → z.Tier N
  shines {κ y : ℝ} {u : (stage g).Strings → ℝ} :
    κ ≤ B → y ∈ Set.Icc 0 B → a.flicker κ u →
    (∀ m ∈ V, x.label ∈ a.trace m →
      ∀ z ∈ a.ball m D, a.paradigm z → (y+ε)*D ≤ u z) →
    y*τ ≤ u (fun _ => x.string false)


structure Cut (Y : Set (l.RootDay (g.y ()))) : Prop where
  mono {D D' : ℝ} : 0 < D → D ≤ D' → toll D ≤ toll D'
  lit : a.Lit Y
  pays : a.Pays toll
  sweep {B ε : ℝ} : 0 < B → 0 < ε →
    ∃ V : Set M, V.Finite ∧ ∃ H > 0, ∀ D ≥ H,
      ∃ N, ∀ x, ∀ τ ∈ Set.Ioo 0 (toll D x),
        ∃ w : l.Window, w.1 = 1 ∧ a.Beam N (x.window w) D τ V B ε

end Gem

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
