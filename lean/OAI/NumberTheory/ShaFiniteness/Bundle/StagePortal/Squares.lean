module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Basic

/-!
# Squares and cuts through links
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness

namespace StagePortal.Link

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} {P : StagePortal s C D}
variable {X Y Z U : ObFam C} {x y z u : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z) (o : P.Link U u)

theorem map_triangle {f : X.Arrow Y} {g : Y.Arrow Z} {h : X.Arrow Z}
    (e : ∀ i, (g i).comp (f i) = h i) :
    (m.map n g).comp (l.map m f) = l.map n h := by
  rw [← map_comp, funext e]

theorem map_square {f : X.Arrow Y} {g : Y.Arrow U} {h : X.Arrow Z} {k : Z.Arrow U}
    (e : ∀ i, (g i).comp (f i) = (k i).comp (h i)) :
    (m.map o g).comp (l.map m f) = (n.map o k).comp (l.map n h) := by
  rw [← map_comp, ← map_comp, funext e]

theorem range_inf_range {f : X.Arrow Z} {g : Y.Arrow Z}
    (h : ∀ i, (f i).range ⊓ (g i).range = ⊥) :
    (l.map n f).range ⊓ (m.map n g).range = ⊥ := by
  rw [← cut_range, ← cut_range, ← cut_inf, funext h, cut_bot]

theorem cut_finset_sup {ι : Type*} (t : Finset ι) (V : ι → X.Cuts) :
    l.cut (fun i => t.sup (fun j => V j i)) = t.sup (fun j => l.cut (V j)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp_rw [Finset.sup_insert, cut_sup, ih]

theorem cut_iSup [∀ i, (C i).Full] [D.Full] {ι : Type*} [Finite ι] (V : ι → X.Cuts) :
    l.cut (fun i => ⨆ j, V j i) = ⨆ j, l.cut (V j) := by
  let := Fintype.ofFinite ι
  simpa [Finset.sup_eq_iSup] using l.cut_finset_sup Finset.univ V

end StagePortal.Link

end OAI.NumberTheory.ShaFiniteness
