module

public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Embeddings and pullbacks

To bundle an embedding over a row functor `F`, use
`S.Embedding (T.pull F)`. We provide helpers e.g.
`Embedding.transPull` for composition.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

universe u

variable {C D E : Ac.{u}} [Tensor C] [Rows C] [Tensor D] [Rows D] [Tensor E] [Rows E]
  {a b c : Bool}

section
variable {S : LMS D b} {T : LMS D c}

def Embedding.pull (e : S.Embedding T) (F : RowFun C D) :
    (S.pull F).Embedding (T.pull F) where
  toFun x := e x
  dist_map _ _ := e.dist_map _ _
  map_zero A := e.map_zero _
  map_act _ _ := e.map_act _ _
  map_shift _ _ := e.map_shift _ _
  map_sum h x y := by rw [pull_sum, e.map_act, e.map_sum]; rfl
  map_mul x y := by rw [pull_mul, e.map_act, e.map_mul]; rfl

def Solar.pull (e : S.Solar T) (F : RowFun C D) :
    (S.pull F).Solar (T.pull F) where
  toFun x := e x
  dist_le _ _ := e.dist_le _ _
  dist_zero _ := e.dist_zero _
  map_act _ _ := e.map_act _ _
  map_shift _ _ := e.map_shift _ _
  map_sum h x y := by rw [pull_sum, e.map_act, e.map_sum]; rfl
  map_mul x y := by rw [pull_mul, e.map_act, e.map_mul]; rfl

end

section
variable (S : LMS C a)

/-- Identity into pullback by identity. -/
def idPull : S.Embedding (S.pull (.id C)) where
  toFun x := x
  dist_map _ _ := rfl
  map_zero _ := rfl
  map_act _ _ := rfl
  map_shift _ _ := rfl
  map_sum h x y := by rw [pull_sum, RowFun.id_sumIso, act_refl]
  map_mul x y := by rw [pull_mul, RowFun.id_mulIso]; exact (S.act_refl _).symm

def pullId : (S.pull (.id C)).Embedding S where
  toFun x := x
  dist_map _ _ := rfl
  map_zero _ := rfl
  map_act _ _ := rfl
  map_shift _ _ := rfl
  map_sum h x y := (S.idPull.map_sum h x y).symm
  map_mul x y := (S.idPull.map_mul x y).symm

end

section
variable (S : LMS E c) (F : RowFun C D) (G : RowFun D E)

/-- From successive pullbacks to pullback by a composite. -/
def pullSeq : ((S.pull G).pull F).Embedding (S.pull (F.seq G)) where
  toFun x := x
  dist_map _ _ := rfl
  map_zero _ := rfl
  map_act _ _ := rfl
  map_shift _ _ := rfl
  map_sum h x y := by rw [pull_sum (F := F.seq G), RowFun.seq_sumIso, act_trans]; rfl
  map_mul x y := by rw [pull_mul (F := F.seq G), RowFun.seq_mulIso, act_trans]; rfl

def seqPull : (S.pull (F.seq G)).Embedding ((S.pull G).pull F) where
  toFun x := x
  dist_map _ _ := rfl
  map_zero _ := rfl
  map_act _ _ := rfl
  map_shift _ _ := rfl
  map_sum h x y := ((S.pullSeq F G).map_sum h x y).symm
  map_mul x y := ((S.pullSeq F G).map_mul x y).symm

end

/-- Compose over row functors. -/
def Embedding.transPull {S : LMS C a} {T : LMS D b} {U : LMS E c}
    {F : RowFun C D} {G : RowFun D E} (e : S.Embedding (T.pull F))
    (f : T.Embedding (U.pull G)) :
    S.Embedding (U.pull (F.seq G)) :=
  (e.trans (f.pull F)).trans (U.pullSeq F G)

section
variable (S : LMS D b) (F G : RowFun C D)

/-- Transport along monoidal natural isomorphism. -/
def pullBridge (t : TI F.toTFun G.toTFun) (h : F.grade = G.grade) :
    (S.pull F).Embedding (S.pull G) where
  toFun {A} := S.act (F.bridge G t h A)
  dist_map _ _ := by exact S.dist_act ..
  map_zero _ := S.act_zero _
  map_act e x := by rw [pull_act, pull_act, ← act_trans, F.rowIso_bridge, act_trans]
  map_shift _ _ := S.act_shift ..
  map_sum k x y := by
    rw [pull_sum, pull_sum, ← act_trans, F.sumIso_bridge, act_trans, act_sum]
  map_mul x y := by
    rw [pull_mul, pull_mul, ← act_trans, F.mulIso_bridge, act_trans, act_mul]

end

section
variable (S : LMS D b) (F : RowFun C D)

theorem pull_centered {A : Row C} (x : (S.pull F) A) :
    (S.pull F).Centered x ↔ S.Centered x := by
  unfold Centered
  rw [pull_mul]
  have h : dist (S.act (F.mulIso A A) (S.mul x x)) 0 = dist (S.mul x x) 0 := by
    rw [← S.act_zero (F.mulIso A A), dist_act]
  rw [h]

instance [S.Pure] : (S.pull F).Pure :=
  ⟨fun _ h => (S.pull_centered F _).mpr (Pure.centered _ h)⟩

theorem Split.of_pull {A : Row C} {x : (S.pull F) A} (h : (S.pull F).Split x) :
    S.Split x := by
  induction h with
  | zero => exact .zero _
  | shift _ r ih => exact ih.shift r
  | act _ e ih => exact ih.act _
  | sum _ _ h ih ih' => exact (ih.sum ih' (F.same h)).act _

end

section Apply

theorem Embedding.pull_apply {S : LMS D b} {T : LMS D c} (e : S.Embedding T)
    (F : RowFun C D) {A : Row C} (x : (S.pull F) A) :
    e.pull F x = e x := rfl

theorem Solar.pull_apply {S : LMS D b} {T : LMS D c} (e : S.Solar T)
    (F : RowFun C D) {A : Row C} (x : (S.pull F) A) :
    e.pull F x = e x := rfl

theorem idPull_apply (S : LMS C a) {A : Row C} (x : S A) : S.idPull x = x := rfl
theorem pullId_apply (S : LMS C a) {A : Row C} (x : (S.pull (.id C)) A) :
    S.pullId x = x := rfl

theorem pullSeq_apply (S : LMS E c) (F : RowFun C D) (G : RowFun D E)
    {A : Row C} (x : ((S.pull G).pull F) A) : S.pullSeq F G x = x := rfl

theorem seqPull_apply (S : LMS E c) (F : RowFun C D) (G : RowFun D E)
    {A : Row C} (x : (S.pull (F.seq G)) A) : S.seqPull F G x = x := rfl

theorem Embedding.transPull_apply {S : LMS C a} {T : LMS D b} {U : LMS E c}
    {F : RowFun C D} {G : RowFun D E} (e : S.Embedding (T.pull F))
    (f : T.Embedding (U.pull G)) {A : Row C} (x : S A) :
    e.transPull f x = f (e x) := rfl

theorem pullBridge_apply (S : LMS D b) (F G : RowFun C D)
    (t : TI F.toTFun G.toTFun) (h : F.grade = G.grade) {A : Row C} (x : (S.pull F) A) :
    S.pullBridge F G t h x = S.act (F.bridge G t h A) x := rfl

end Apply
end OAI.NumberTheory.Langlands.LMS
