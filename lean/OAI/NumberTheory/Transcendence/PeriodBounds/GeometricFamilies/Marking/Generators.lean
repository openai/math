module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality

/-!
# Geometric generators

For *Arithmetic estimates* §8, with a single global de Rham frame in the case of panels;
one can take frames locally on the base.
Maps given with coordinates attaining prescribed recipes. Includes both
arrows of the relative sequence (via Cell cone for connecting).

Uses/adapts earlier work throughout, particularly the deck and frame constructions.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Module
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open MarkedSystems

/-- Geometric panels/rails, pullbacks and maps. -/
class MarkedGeneratorLaws : Prop where
  rail (p : ℕ) [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {X : Cell (SchFT H.A)} {i : ℤ}
      (hX : Compatible X) (m : Marking H n X i) :
    ∃! R : HodgeSystem p H n, m.DefinesRail R
  panel (p : ℕ) [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {X : Cell (SchFT H.A)} {i : ℤ}
      (hX : Compatible X) (m : Marking H n X i)
      (d : Basis n H.A (X.HN i)) :
    ∃! P : Panel p H n, m.DefinesPeriodFrame d P

  rail_map {p : ℕ} [Fact p.Prime] {H : Hall}
      {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
      {X Y : Cell (SchFT H.A)} {i : ℤ}
      (hX : Compatible X) (hY : Compatible Y)
      {m : Marking H n X i} {k : Marking H l Y i}
      {R : HodgeSystem p H n} {S : HodgeSystem p H l}
      (hR : m.DefinesRail R) (hS : k.DefinesRail S)
      (f : Y ⟶ X) :
    ∃ g : HodgeSystem.Map R S,
      ∀ s, Expresses g.β (Cell.pullB _ ℚ i f ∘ m.b s) (k.b s)

  panel_map {p : ℕ} [Fact p.Prime] {H : Hall}
      {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
      {X Y : Cell (SchFT H.A)} {i : ℤ}
      (hX : Compatible X) (hY : Compatible Y)
      {m : Marking H n X i} {k : Marking H l Y i}
      {d : Basis n H.A (X.HN i)} {d' : Basis l H.A (Y.HN i)}
      {R : Panel p H n} {S : Panel p H l}
      (hR : m.DefinesPeriodFrame d R) (hS : k.DefinesPeriodFrame d' S)
      (f : Y ⟶ X) :
    ∃ g : Panel.Map R S,
      Expresses g.dR (Cell.pullN i f ∘ d) d' ∧
      ∀ s, Expresses g.β (Cell.pullB _ ℚ i f ∘ m.b s) (k.b s)

  rail_delta {p : ℕ} [Fact p.Prime] {H : Hall}
      {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
      {X Y : Cell (SchFT H.A)} {i j : ℤ} {f : X ⟶ Y}
      (hX : Compatible X) (hY : Compatible Y) (hc : Compatible (Cell.cone f))
      {m : Marking H n X i} {k : Marking H l (Cell.cone f) j}
      {R : HodgeSystem p H n} {S : HodgeSystem p H l}
      (hR : m.DefinesRail R) (hS : k.DefinesRail S)
      (e : i + 1 = j) :
    ∃ g : HodgeSystem.Map R S,
      ∀ s, Expresses g.β (Cell.δB _ ℚ f e ∘ m.b s) (k.b s)

  panel_delta {p : ℕ} [Fact p.Prime] {H : Hall}
      {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
      {X Y : Cell (SchFT H.A)} {i j : ℤ} {f : X ⟶ Y}
      (hX : Compatible X) (hY : Compatible Y) (hc : Compatible (Cell.cone f))
      {m : Marking H n X i} {k : Marking H l (Cell.cone f) j}
      {d : Basis n H.A (X.HN i)} {d' : Basis l H.A ((Cell.cone f).HN j)}
      {R : Panel p H n} {S : Panel p H l}
      (hR : m.DefinesPeriodFrame d R) (hS : k.DefinesPeriodFrame d' S)
      (e : i + 1 = j) :
    ∃ g : Panel.Map R S,
      Expresses g.dR (Cell.coneδ (OAI.NumberTheory.Transcendence.Geo.N H.A) f e ∘ d) d' ∧
      ∀ s, Expresses g.β (Cell.δB _ ℚ f e ∘ m.b s) (k.b s)

  rail_pull {p : ℕ} [Fact p.Prime] {H J : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {X : Cell (SchFT H.A)} {Y : Cell (SchFT J.A)} {i : ℤ}
      (hX : Compatible X)
      {m : Marking H n X i} {k : Marking J n Y i}
      {f : Pass J H} {u : Cell.Along Y X (Sp.map f.ψ)}
      (hu : u.IsCart) (h : m.PullsTo k f u)
      {R : HodgeSystem p H n} (hR : m.DefinesRail R) :
    k.DefinesRail (R.pull f)

  panel_pull {p : ℕ} [Fact p.Prime] {H J : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {X : Cell (SchFT H.A)} {Y : Cell (SchFT J.A)} {i : ℤ}
      (hX : Compatible X)
      {m : Marking H n X i} {k : Marking J n Y i}
      {f : Pass J H} {u : Cell.Along Y X (Sp.map f.ψ)}
      (hu : u.IsCart) (h : m.PullsTo k f u)
      {d : Basis n H.A (X.HN i)} {P : Panel p H n} (hP : m.DefinesPeriodFrame d P) :
    ∃ d', k.DefinesPeriodFrame d' (P.pull f) ∧ ∀ j, u.pullN i (d j) = d' j

  geo {p : ℕ} [Fact p.Prime] {H J : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {P : Panel p H n} (h : P.Geo) (f : Pass J H) :
    (P.pull f).Geo

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
