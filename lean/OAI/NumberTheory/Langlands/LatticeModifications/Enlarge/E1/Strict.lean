module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Arrival
public import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Strict

/-!
# E1 issuance, strict studio

Syntax for evaluation comparison and pinning even on live raw values.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1

open _root_.CategoryTheory DG
open scoped Ac

set_option autoImplicit false

-- reduce defeq costs
set_option backward.isDefEq.lazyProjDelta false

open Bonus Emission PIT Supply FullTest Probe Lab

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable [Serre.Available.{0}] [Db.Law] {P : Port K T}
variable {π : (I → Tokens) → Prop} {s : ℕ → ℕ}
variable {m : Seal.Mode} {e : P.Extension} {z : P.Sibling m e}
variable {st : Stamp (studio P π)} {p : Posted st (orthant P.F) m (P.A.sec m) z.seeds}
variable {σ : Type} [Finite σ] {d : σ → ℕ} {r : Coax.Rule P d} {v : Stencil σ P.F}

/-- On Arrival at a strict studio. The *same* target frame identification
as on the measured generators: whatever pin and match we actually took. -/
def Strict (x : (gauge P.bill.studio P.F.cone m).Ready)
    (a : Arrival (P.F.degrees s) p)
    (h : Coax.Receipt P π s r) (k : r.Calibrated P.bill.edict v) : Prop :=
  ∃ c : Compare P.bill.studio (m := m) (L := P.F.cone) a.endpoint k.pencil (h.issue k),
    ∀ i t l,
      ((c.read t).app (P.earned m i)).hom ≫ₐ
          (a.frame i ((h.issue k).f.obj t) l).hom =
      a.endpoint.loc.map (x.snap (P.key i) (k.pencil.f.obj t) l).hom

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1
