module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Strict

/-!
# E1 simultaneous comparison

Through enlargement even across all common packets at once.
Compatibility with all common raw arrows.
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

variable (x : (gauge P.bill.studio P.F.cone m).Ready) (a : Arrival (P.F.degrees s) p)

structure Fleet where
  read (t : Joint P π) :
    AI (((gauge P.bill.studio P.F.cone m).Γ t.left).seq a.endpoint.loc)
      (a.endpoint.j.seq (a.endpoint.Γ t.right))
  beam (t u : Joint P π) (f)
      (_ : P.bill.edict.program.Go false t.sheet u.sheet f)
      (_ : (stock P π).book.Go false t.sheet u.sheet f) (X) :
    ((read t).app X).hom ≫ₐ
        (a.endpoint.beam ((stock P π).book.arrow t.right u.right f)).app (a.endpoint.j X) =
    a.endpoint.loc.map (((gauge P.bill.studio P.F.cone m).beam
      (P.bill.edict.program.arrow t.left u.left f)).app X) ≫ₐ ((read u).app X).hom
  frame (i) (t : Joint P π) (h : t.live i) :
    ((read t).app (P.earned m i)).hom ≫ₐ (a.frame i t.right h).hom =
      a.endpoint.loc.map (x.snap (P.key i) t.left h).hom

namespace Fleet

variable {x a}

abbrev joint (h : Coax.Print P π r) (t : Line ℚ d) : Joint P π :=
  ⟨r.sheet t, h.runs.accepts t, h.acts.allowed t⟩

variable (b : Fleet x a)
variable (h : Coax.Receipt P π s r) (k : r.Calibrated P.bill.edict v)

abbrev compare : Compare P.bill.studio (m := m) (L := P.F.cone)
    a.endpoint k.pencil (h.issue k) where
  read t := b.read (joint h.toPrint t)
  beam {t u} f := b.beam (joint h.toPrint t) (joint h.toPrint u) _
    (h.runs.go f) (h.acts.go f)

include b in
theorem strict : Strict x a h k :=
  ⟨b.compare h k, fun i t => b.frame i (joint h.toPrint t)⟩

end Fleet

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1
