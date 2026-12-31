module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Vertex
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicTest

/-!
# Polygon travel over a tag-inverted base

Formula for the test matrix and its prefixes in terms of the traveling
frames at vertices. Recovers normalization factors explicitly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E R : Type} [CommRing R]

namespace Step

open Classical in
lemma cut_diag (s : Step n E) (e : E) (z : Rˣ) :
    s.cut e z.val =
      (z ^ (if s.factor = e ∧ s.down = false then (1:ℤ) else 0)).val •
        (s.diag z e).val := by
  change _ = _ • Gauge.matrix (s.diag z) e
  rw [matrix_diag]
  by_cases h : s.factor = e
  · subst e
    rw [cut, ite_eq_left rfl, shrink]
    ext i j
    cases d : s.down <;> simp [d, High, Matrix.diagonal_apply]
    split_ifs <;> first | omega | simp
  · rw [s.cut_idle _ _ h]
    simp [h, Ne.symm h]

end Step

namespace Polygon

variable {w : List (Step n E)} (b : Polygon w)
  (z : Rˣ) (x : Input w R)
  (g : Fin (w.length+1) → Gauge n E R)

def Travel : Prop :=
  ∀ i : Fin w.length, g i.succ =
    g i.castSucc * x i * (w.get i).diag z

variable {z x g} (tr : Travel z x g)
include tr

lemma travel_arrow (i : b.Edge) :
    (g (b.vertex i.castSucc) b.factor).val * b.arrow z.val x i =
      (z ^ b.correction i).val • (g (b.vertex i.succ) b.factor).val := by
  classical
  simp only [arrow, Step.cut_diag, b.vertex_castSucc, b.vertex_succ]
  split
  · rename_i hd
    rw [mul_smul_comm, mul_smul_comm, tr, correction, step, ite_eq_left hd, ← mul_assoc]
    rfl
  · rename_i hd
    rw [smul_mul_assoc, mul_smul_comm, tr, correction, step, ite_eq_right hd, Step.diag_rev]
    congr 1
    simp [← mul_assoc]

lemma travel_pre (v : b.Vertex) :
    (g (b.vertex 0) b.factor).val * b.pre z.val x v =
      (z ^ b.offset v).val • (g (b.vertex v) b.factor).val := by
  induction v using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [pre_succ, ← mul_assoc, ih, smul_mul_assoc,
      b.travel_arrow tr, offset_succ, zpow_add, Units.val_mul, mul_smul]

lemma travel_test :
    (g (b.vertex 0) b.factor).val * b.test z.val x =
      (z ^ b.offset (Fin.last _)).val • (g (b.vertex (Fin.last _)) b.factor).val :=
  b.travel_pre tr _

end Polygon

namespace Profile

variable {P : Profile n E}

/-- The input for testing mosaic polygons. -/
def VertexData.input (x : P.VertexData R) : Polygon.Input P.word R :=
  fun i => x.before (.inl i)

lemma VertexData.input_map {S : Type} [CommRing S] (f : R →+* S)
    (x : P.VertexData R) : (map f x).input = x.input.map f := rfl

lemma VertexData.travel_input (x : P.VertexData R) (t : P.Panel → Rˣ)
    (z : Rˣ) (hz : ∀ i, t (.inl i) = z) :
    Polygon.Travel z x.input (x.travel t) := by
  intro i
  rw [travel_succ, move, ← mul_assoc, hz]
  rfl

namespace Actors

variable {t : P.Panel → R} (F : Gauge n E R →* Gauge n E R)
  (z : R) (hz : ∀ i, t (.inl i) = z)
  (a : P.Actors t) (x : P.VertexData R)

include hz

lemma related_act :
    Polygon.Input.Related z x.input (act F a x).input (fun v => left F v a) := by
  intro i
  refine ⟨Step.Edge.src (a.edge (.inl i)), ?_, ?_⟩
  · rw [← hz i]
    exact (a.edge (.inl i)).across
  · exact inv_mul_cancel_right _ _

open Gauge (matrix)

lemma test_act (b : Polygon P.word) :
    b.test z (act F a x).input *
        matrix (left F (b.vertex (Fin.last _)) a) b.factor =
      matrix (left F (b.vertex 0) a) b.factor * b.test z x.input :=
  b.relates_test (related_act F z hz a x)

end Actors
end Profile
end OAI.NumberTheory.Langlands.LatticeModifications
