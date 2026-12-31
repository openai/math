module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData.Boards
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Block

/-! ## Two frames along an edge, in *actual*, not normalized, lattices -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData
open Baton

variable {p n : ℕ} [Fact p.Prime] {E : Type} {P : Profile n E}
    {A B : Type} [CommRing A] [CommRing B]
    (x : P.VertexData (WittVector p A)) (j : P.Leg)

local notation "y" => P.word.get j

def silk : Bool → MatUnit n (Ghost p A)
  | true => x.crown j
  | false => x.walker j.succ (y).factor

lemma map_silk (f : A →+* B) (t) :
    MatUnit.map (Ghost.map f) (x.silk j t) = (map (WittVector.map f) x).silk j t := by
  cases t
  · exact congrFun (x.map_walker _ j.succ) _
  · exact map_crown ..

def post : Bool → Fin (P.word.length + 1)
  | true => j.castSucc
  | false => j.succ

lemma silk_out :
    x.silk j false = x.silk j true * (y).diag (Lat.power p A 1) (y).factor := by
  rw [silk,silk,walker_succ]
  rfl

lemma silk_col (hy : (y).rank = 1) (i) (ne : i ≠ (y).zeroIdx) :
    (x.silk j false).val.col i = (x.silk j true).val.col i := by
  classical
  funext r
  have : ¬ i.val < (y).rank := by
    intro lt
    apply ne
    exact Fin.ext (by change i.val = 0; omega)
  rw [silk_out, Units.val_mul]
  change ((x.silk j true).val * Gauge.matrix ((y).diag (Lat.power p A 1)) (y).factor) r i = _
  rw [Step.matrix_diag, Matrix.mul_diagonal, ite_eq_right (this ∘ And.right),mul_one]
  rfl

variable [AG.ZeroCast A p] [PerfectRing A p]

lemma silk_steps (t) :
    x.steps.v (post j t).val (y).factor = Lat.ofFrame (x.silk j t) := by
  cases t
  · rw [steps_v]; rfl
  · exact crown_steps ..

lemma silk_erase (hy : (y).rank = 1) (t) (i) (ne : i ≠ (y).zeroIdx) :
    (x.silk j t).val.col i ∈ (Lat.ofFrame (x.silk j (!t))).sub := by
  rw [show (x.silk j t).val.col i = (x.silk j (!t)).val.col i from by
    cases t
    · exact silk_col x j hy i ne
    · exact (silk_col x j hy i ne).symm]
  exact Columns.col_mem ..

open Step.Edge (src dst)
variable {x} {z : P.VertexData (WittVector p A)} {g : GaugeW p n E A} {a : P.Baton p A}

lemma silk_move (s : Sends ⊤ x z g a) (t) :
    emit g (y).factor * x.silk j t =
      z.silk j t * emit
        (if t then src (a.edge (.inl j)) else dst (a.edge (.inl j))) (y).factor := by
  cases t
  · exact (congrFun (s.arrives j.succ) (y).factor).symm
  · exact crown_move j s

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData
