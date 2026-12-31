module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Pour
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Profit
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
import OAI.NumberTheory.Langlands.LatticeModifications.Bask
import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch.Projects
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler

/-!
# Univariate pencil display even for a profiting presentation
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open Lab DG Probe

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} [Fintype ι] {U : Studio ι} {d : ι → ℕ} {b : ℕ}
  {m : Seal.Mode} {V : Venue (orthant ι)} {g : U.seed.Rep V.C.Obj}
  {s : Stencil Unit ι} {r : Unit → ℕ} {M : Metal}
  {T : Roll U.seed U.test.Packet M.C.Obj}

theorem Profit.fuel (p : Profit d U b m V g) : Fuel d U.test :=
  ⟨⟨_, p.lease.1.rich⟩, p.axis, p.cone⟩

theorem Profit.display [CanvasLaw] [Test.RFLaw] {k : ℕ}
    (p : Profit d U b m V g) (v : V.P.Bench k)
    (y : M.Good) (w : Watch d M T V.P.price g)
    (P : U.test.Pencil r s)
    {z : Unit → ℂ} {q} (hz : z ∈ upper)
    (h : s.route z ∈ (orthant ι).ctube) (a : V.P.Redeems (s.route z) q) :
    (V.P.price q).Display (M.tariff y r z) (w.flame P).h :=
  (w.softly P y p.fuel v).display v a hz h y

variable {S : Test ι} {G : DG.Graph}
  {R : Roll G S.Packet M.C.Obj} {h : G.Rep V.C.Obj}

/-- At any line packet, the evaluation has coefficient charge given by
the section Euler polynomial. -/
theorem Watch.line_cost (v : V.P.Bench b) {Q} (c : Charter d S M Q)
    (w : Watch d M R V.P.price h)
    (t : S.Packet) (r : S.rank t = 1) (X) :
    M.price.Z ((w.seen t).obj X) = MvPolynomial.eval (fun i => (S.label t i : ℂ)) (V.P.χ X) := by
  classical
  obtain ⟨l, hl⟩ := c.lines
  let y := S.label t
  let l' x := if x = y then t else l x
  have k : Lines S l' := by
    intro x
    unfold l'
    split
    · rename_i hx
      exact ⟨r, hx.symm⟩
    · exact hl _
  obtain ⟨p, -, left, right⟩ := (c.model k).charge (w.view.h.obj X)
  have e : p = V.P.χ X := by
    apply (orthant ι).ext_on_tube
    intro z hz
    rw [← right z hz, ← v.charge hz]
    exact (w.display c hz).charge X
  rw [← e]
  have a : l' y = t := ite_eq_left rfl
  convert left y using 1
  unfold evalLines
  rw [a]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Licence

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1

set_option autoImplicit false

open _root_.CategoryTheory DG
open scoped Ac

-- reduce defeq costs
set_option backward.isDefEq.lazyProjDelta false

open Pair Probe Tramline Illum Exchange.Borealis PIT Supply FullTest Lab

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {spool : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode} {wide : Qty → Prop}

variable {x : Bare spool F m c wide}
variable {e : (port x).Extension} {z : (port x).Sibling c e}
variable {π : (I → Tokens) → Prop} {s : ℕ → ℕ}
variable {st : Stamp (studio (port x) π)} {p : Posted st (orthant F) c x.O.venue z.seeds}
variable {a : Arrival (F.degrees s) p} {k : ℕ} {g : Boarding x k}

open Licence

variable [CanvasLaw] [Test.RFLaw]

theorem Applicable.savor (h : Applicable a g)
    {b : ℕ} (t : Profit (F.degrees s) st.studio b c
      (st.address (orthant F) c) ((st.studio.stage (orthant F)).gen c)) : Savor h := by
  have v := t.lease.1.bench c
  have y := a.a.good.metal
  refine ⟨⟨h.redeem.mem, ?_⟩,
    t.display v y a.w h.pencil (fun _ => h.im_pos) h.closed h.redeem⟩
  obtain ⟨_, _, f, u, d⟩ := h.facets
  exact a.w.projects h.pencil y t.fuel v f u d h.redeem h.closed a.a.zeroth

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1
