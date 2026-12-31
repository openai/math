module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.SquareScore
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Voice
import OAI.NumberTheory.Langlands.Dominance
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.Emit

/-!
# Echoes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac

variable {N : Ac.{0}} [Tensor N] {F X Y X' Y' i : Badges} {H J : Finset Badges}
  {d : Cell Badge} {c : Cost N} {w : Weave N Badge}

namespace Stock
variable (h : Stock F c w)
include h

lemma field_null (k : Compatible F d H J) :
    (fieldProblem w d J X).null c = null w c ⟨X,d.G⟩ := by
  let p := w.cell ⟨X,d.G⟩
  let q := fieldProblem w d J X
  let g : Layer p := ⟨q.X,q.Y,q.leg⟩
  have iso (Y) := h.valid.toValid.enlarge_iso Y k.cat.symm k.sub
  exact g.amplified h.workshop.toMeter (fun _ => w.enlarge X d.G H J)
    (fun e => w.enlarge (X ∪ e.j) d.G H J)
    (h.light H (k.cat.left.trans k.sub))
    (fun _ => iso _) (fun _ => iso _)
    (fun e b => h.valid.toValid.emit_enlarge _ _ k.cat.symm k.sub e.mates.mem b)

lemma loss_enlarge {i} (sub : H ⊆ F.powerset) (m : i ∈ H) (X Y b) :
    c.loss (w.emit X Y H i b) = c.loss (w.emit X Y {i} i b) := by
  have k := cat_sdiff (singleton_subset_iff.mpr m)
  have v := h.valid.toValid
  exact loss_amplified h.workshop.toMeter (h.light _ (k.right.trans sub))
    (v.enlarge_iso X k sub) (v.enlarge_iso Y k sub)
    (v.emit_enlarge X Y k sub (mem_singleton_self _) b)

lemma sound (k : Compatible F d H J) : Speech F c w d H J where
  null r := by rw [←r.cat.eq]; exact h.field_null k
  loss := h.loss_speak k
  speak_emit {X X' Y Y' i} r z p m b u s := by
    have p' : CatWords X' i Y' :=
      deg_cat (by rw [←z.cat.add,←p.add,add_right_comm,r.cat.add])
    have e := h.valid.toValid.emit_left r.cat p' p z.fits.sub k.cat k.sub m b
    unfold speak
    erw [one_post,e,Insert.one_left]
  zero {X X'} r u := by
    have f : d.Fits F := ⟨r.cat.right.trans r.fits.sub,r.fits.grains,
      fun m => (r.fits.apart m).mono_left r.cat.right⟩
    apply address_zero
    intro e
    let p := e.j
    have m : p ∈ d.G := e.mates.mem
    have cp : CatWords X' p (X' ∪ p) := ⟨r.fits.apart m,rfl⟩
    have dp : CatWords d.A p (d.A ∪ p) := ⟨f.apart m,rfl⟩
    have er (b : Bool) := h.valid.toValid.emit_right r.cat cp dp
      (union_subset r.fits.sub (mem_powerset.mp (f.grains m))) k.cat k.sub m b
    unfold speak
    erw [one_post,one_post,er false,er true,←Insert.one_push,←Insert.one_push,
      Mor.seq_assoc,Mor.seq_assoc,←wr_seq,←wr_seq,coord_pair h f e]

lemma echo : Echo F c w := ⟨h.sound,h.valid.toValid.emit_comm,h.loss_enlarge⟩

end Stock

theorem couple : Couple := ⟨fun h => h.echo.coupling h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
