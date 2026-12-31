module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceRegalia
public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceCurtain

/-!
# Ignition: paid admission for a maker script
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement

open _root_.CategoryTheory DG Collapse Lab PIT Wall Chord Teller

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {n : ℕ}

abbrev base (P : Counter S σ) (F : Folio M D P.ι) (q : P.E →+ D) :
    Berth M D P := ⟨F.bill,q⟩

class Ignition (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop where
  fuse {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {F : Folio M D P.ι} {q : P.E →+ D} {n : ℕ}
    {k : Bench.Cart M.bench N}
    {a : (base P F q).feasible} {t : Performance ((base P F q).scene.sec .full).C N}
    {s : P.dir.desk.Script} :
    F.Patron k P.footing.cone .full t → Letter (base P F q) n a .full →
    P.dir.Eligible s → Split P.dir.desk s →
    charge (base P F q) a .full s ∈ ((base P F q).scene.sec .full).curtain t

end OAI.NumberTheory.Langlands.LatticeModifications.Denouement
