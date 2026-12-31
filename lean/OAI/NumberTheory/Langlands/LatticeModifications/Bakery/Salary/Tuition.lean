module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Valid.Stretch
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Travels
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Shelter

/-!
# Tuition covers relief exams
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

open Wall Lab

namespace Salary

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {Q : Counter S s.F}

namespace Valid

open LinearAlgebra.Langlands

variable {a : Salary s v Q} (h : a.Valid)
include h

lemma safe {d x b} (p : Q.Protected (qr (Q.ledger.label x b)) d) :
    a.bill.Safe d x b := by
  intro u i
  change Q.Protected (a.bill.label (u,b)) d
  rw [← add_sub_cancel (s.here x) u, label_add, label_here]
  have go {z} (shelter : Q.Shelter d z) :
      Q.Shelter d (z + Q.hor (u - s.here x)) := by
    obtain ⟨y,pos,t⟩ := shelter
    refine ⟨y + Q.hor (u - s.here x), ?_, ?_⟩
    · rw [map_add]
      apply PointedCone.add_mem_algInterior pos
      exact (h.healthy.hor_silver (sub_nonneg.mpr i.1)).2.2
    · simpa using t
  refine ⟨go p.1, ?_⟩
  rw [add_right_comm]
  exact go p.2

lemma hot {x b} (l : Q.ledger.live x b) (z : Q.ledger.heading.pos x b) :
    a.bill.Hot x b := by
  refine ⟨h.fits l le_rfl, ?_⟩
  rw [label_here]
  exact (h.healthy.pos.mp z).2.2

variable [Kit]

lemma bill_backed : a.bill.Backed Q.ledger.heading :=
  Kit.bill h.mild h.ready h.recipe h.bill

lemma separates {d : Fin 2 → Q.E} (g : Q.desk.apart (d 0) (d 1)) (scopeY) :
    a.office.Separates s scopeY Q.ledger.heading (fun i => (d i).val) :=
  h.bill_backed.separates g scopeY

end Valid

namespace Tuition

variable {a : Salary s v Q} (h : a.Valid)
    {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M}
    {f : ∀ j, StepOp (Y j) E} {w : Qty} {b : Q.Yaw}
include h

lemma rider (g : a.Tuition f w b) :
    a.recipe.Rider a.orchard.native (a.recipe.native w b) w b f where
  valid := h.ready.sound
  road := h.mix
  ample := g.ample
  live := h.live g.live le_rfl
  width := rfl
  fee := rfl
  raises := by
    obtain ⟨wh,i⟩ := h.heading.bright g.live
    exact h.raises wh.supports wh.nonneg i
  play := g.play

variable [Kit]

lemma walks (g : a.Tuition f w b) (team : Team s w Y) :
    WalksFee s a.office.duo Q.ledger.heading w b f :=
  h.backed.walks team (g.rider h)

lemma late (g : a.Tuition f w b) (team : Team s w Y)
    (cap : a.q.Capped) (spare : RoleSpare s.U (full Y))
    (z : Q.ledger.heading.pos w b)
    {x y d} (p : Q.Protected (qr (Q.ledger.label x y)) d)
    (c : Band.Covers Q.ledger.live n d.val x y w b) :
    Band.Late s (RoleSpare s.U) a.office.duo d.val x y b (fun j => Op.ofStep (f j)) :=
  h.bill_backed.late cap team spare (g.rider h) (h.hot g.live z) _ _ _ (h.safe p) c

end Tuition

end Salary

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
