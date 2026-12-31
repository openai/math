module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Pole
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Flute

/-! # Raw gates through a pair of dials -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Filter
open Cache Cache.Freight

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {α : house x U F m ⟶ house y V F n}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {H : Heart} {a : Pole x U F m d s H} {b : Pole y V F n d s H}

/-- Arrow license. -/
abbrev Permit (M : Machine I) := ∀ ⦃v w⦄, Shoot M v w → Prop

abbrev Honest (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    (o : Permit (x.machine m)) :=
  ∀ ⦃v w⦄ (e : Shoot (x.machine m) v w), o e → (x.garden U F m).Legal e

abbrev Pole.flute (a : Pole x U F m d s H) (o : Permit (x.machine m)) :
    Flute x U F m (atTop (α := σ → ℚ)) H where
  via := a.via
  tick := a.dial.tick
  ok := @o

abbrev Pole.rate (a : Pole x U F m d s H) :=
  (a.flute (fun _ _ _ => False)).tube.rate

/-- Allowances independent of license. Uses explicit grain indices. -/
abbrev Beat (a : Pole x U F m d s H) (b : Pole y V F n d s H) :=
  ∀ v w, (a.rate v ≅ b.rate w) → Prop

abbrev Beat.gate (p : Beat a b) (o : Permit (x.machine m)) (r : Permit (y.machine n)) :
    Tube.Gate (a.flute o).tube (b.flute r).tube where
  allows := p _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
