module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.PathAct
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Site
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail

/-! # Wave basic lemmas -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands
open Berk Sampling

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
variable {p : ℝ} {w : S.Panel → ℝ} {u : C.Strings → EReal}

lemma Wavy.rotate (h : C.Wavy p w u) (i : R.JAll) :
    C.Wavy p w (fun x => u (i • x)) where
  bound := h.bound.imp fun _ h _ => h _
  curve := by
    intro A _ _ _ _ _ _ N x ha hx m
    simpa only [Path.strings_move, Path.current, Path.voltage_move] using
      h.curve ha (x.harbor_move i hx) m

lemma Wavy.flat_curve (h : C.Wavy p w u) (hp : 0 ≤ p)
    {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    (ha : IsCurve A) (a : C.FlatArc A) (m : ℝ) :
    WPSHOn (inner F.K A) fun z => -clip m (u (a.strings z)) := by
  have zero (z) : a.path.current w z = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [Path.voltage_zero z a.harbor i,mul_zero]
  simpa only [zero,EReal.coe_zero,sub_zero] using! h.curve ha (a.harbor.mono hp le_rfl) m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
