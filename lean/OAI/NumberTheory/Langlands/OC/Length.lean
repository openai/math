module

public import OAI.NumberTheory.Langlands.OC.StdDiag
public import OAI.NumberTheory.Langlands.OC.Window
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.PlacesBoxBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.OC.Survey.PriceMesh

/-!
# Local image length by standard diagonalization

Matches (amb:localmatrix), also evaluated. For tensoring with
an additional bundle use Place.len_range_tensor and
Place.Eval.len_range_tensor.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

variable {s : Scale} {B : Base} {F : LField} {v : Place F}

variable [WinAPI] [PathAPI] [WireAPI] [AdeleBoxBound]

open Rods

private theorem key (p : Survey s B v) (X Y : Wire s)
    {m : Mat X.space Y.space v.Comp} (h : Cheap m)
    {Z : Space s} {d : Rods Z v.Comp}
    (q : StdDiag m d) :
    Tendsto (size d p.width) s.U (𝓝 (p.price X Y m)) := by
  let T := Wire.leaf Z
  obtain ⟨a,b,i,j,e⟩ := q.back
  have ha : Cheap a := ⟨q.grade.symm,i⟩
  have hb : Cheap b := ⟨h.grade.symm.trans q.grade,j⟩
  have t : Cheap (diag d) := e.symm ▸ ha.seq (h.seq hb)
  have le : p.price T T (diag d) ≤ p.price X Y m := by
    rw [e]
    exact (p.price_seq_le_right T X T ha (h.seq hb)).trans
      (p.price_seq_le_left X Y T h hb)
  obtain ⟨c,g,k,l,u⟩ := q.forward
  have hc : Cheap c := ⟨q.grade,k⟩
  have hg : Cheap g := ⟨q.grade.symm.trans h.grade,l⟩
  have ge : p.price X Y m ≤ p.price T T (diag d) := by
    rw [u]
    exact (p.price_seq_le_right X T Y hc (t.seq hg)).trans
      (p.price_seq_le_left T T Y t hg)
  rw [le_antisymm ge le]
  exact p.tendsto_price_diag T d t.bound

namespace Realization

variable (r : Realization s B) (a b : ℝ) (X Y : Wire s)
variable {m : Mat X.space Y.space v.Comp} {Z : Space s} {d : Rods Z v.Comp}

theorem eval_length (g : X.space.grade = Y.space.grade)
    (h : m.AtMost 0) (q : StdDiag m d) (e : (B.place F v).Eval) :
    Tendsto (size d (Arith.width a b)) s.U
      (𝓝 (e.len (r.win v a b X Y m).range.obj)) :=
  key ⟨r,a,b,e⟩ X Y ⟨g,h⟩ q

open MeasureTheory in
theorem image_length (g : X.space.grade = Y.space.grade)
    (h : m.AtMost 0) (q : StdDiag m d) :
    Tendsto (size d (Arith.width a b)) s.U
      (𝓝 ((B.place F v).len (r.win v a b X Y m).range.obj)) := by
  let U := (r.win v a b X Y m).range
  let e : (B.place F v).Eval := Classical.ofNonempty
  have hh := r.eval_length a b X Y g h q
  have loc := ((B.place F v).isLocal_reduce ..).of_monic U.incl_monic
  have eq : (fun j : (B.place F v).Eval => j.len U.obj) = fun _ => e.len U.obj :=
    funext fun j => tendsto_nhds_unique (hh j) (hh e)
  have val := (B.place F v).integral_len loc
  rw [eq, integral_const] at val
  rw [← val, probReal_univ, one_smul]
  exact hh e

end Realization
end OAI.NumberTheory.Langlands.OC
