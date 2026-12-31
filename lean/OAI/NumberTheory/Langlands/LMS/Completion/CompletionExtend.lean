module

public import OAI.NumberTheory.Langlands.LMS.Embedding
public import OAI.NumberTheory.Langlands.LMS.Basic
public import OAI.NumberTheory.Langlands.LMS.CompletionAPI

/-!
# Extending embeddings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Completion

variable {C : Ac} [Tensor C] [Rows C]
variable {t : Bool} {S : LMS C t} (c : S.Completion)

variable {T : LMS C} (e : S.Embedding T)

theorem exists_extend : ∃ f : c.space.Embedding T, ∀ A (x : S A), f (c.emb x) = e x := by
  have one (A) : ∃ u : c.space A → T A, Continuous u ∧ ∀ x, u (c.emb x) = e x :=
    ⟨_, (uniformContinuous_uniformly_extend (c.emb.isometry A).isUniformInducing (c.dense A)
      (e.isometry A).uniformContinuous).continuous,
      uniformly_extend_of_ind (c.emb.isometry A).isUniformInducing (c.dense A)
        (e.isometry A).uniformContinuous⟩
  choose u cont eq using one
  have pair {A B} {p : c.space A → c.space B → Prop} (x : c.space A) (y : c.space B)
      (h : IsClosed {z : c.space A × c.space B | p z.1 z.2}) (k : ∀ x y, p (c.emb x) (c.emb y)) : p x y :=
    ((c.dense A).prodMap (c.dense B)).induction_on (p := fun z => p z.1 z.2) (x,y) h
      (fun _ => k _ _)
  exact ⟨{
    toFun := u _
    dist_map x y := by
      refine pair (p := fun x y => dist (u _ x) (u _ y) = dist x y) x y
        (isClosed_eq (((cont _).comp continuous_fst).dist ((cont _).comp continuous_snd))
          (continuous_fst.dist continuous_snd)) ?_
      intro x y
      rw [eq, eq, e.dist_map, c.emb.dist_map]
    map_zero A := by rw [← c.emb.map_zero A, eq, e.map_zero]
    map_act i x := by
      refine (c.dense _).induction_on (p := fun x => u _ (c.space.act i x) = T.act i (u _ x)) x
        (isClosed_eq ((cont _).comp (c.space.continuous_act i))
          ((T.continuous_act i).comp (cont _))) ?_
      intro x
      rw [← c.emb.map_act, eq, eq, e.map_act]
    map_shift x t := by
      refine (c.dense _).induction_on (p := fun x => u _ (shift x t) = shift (u _ x) t) x
        (isClosed_eq ((cont _).comp (BTMetric.isometry_shift t).continuous)
          ((BTMetric.isometry_shift t).continuous.comp (cont _))) ?_
      intro x
      rw [← c.emb.map_shift, eq, eq, e.map_shift]
    map_sum h x y := by
      refine pair (p := fun x y => u _ (c.space.sum h x y) = T.sum h (u _ x) (u _ y)) x y
        (isClosed_eq ((cont _).comp (c.space.continuous_sum h))
          ((T.continuous_sum h).comp ((cont _).prodMap (cont _)))) ?_
      intro x y
      rw [← c.emb.map_sum, eq, eq, eq, e.map_sum]
    map_mul {A B} x y := by
      refine pair (p := fun x y => u _ (c.space.mul x y) = T.mul (u _ x) (u _ y)) x y
        (isClosed_eq ((cont _).comp (c.space.continuous_mul A B))
          ((T.continuous_mul A B).comp ((cont _).prodMap (cont _)))) ?_
      intro x y
      rw [← c.emb.map_mul, eq, eq, eq, e.map_mul]
  }, eq⟩

/-- Extend an embedding to the completion. -/
def extend : c.space.Embedding T := (c.exists_extend e).choose

theorem extend_emb {A} (x : S A) : c.extend e (c.emb x) = e x :=
  (c.exists_extend e).choose_spec A x

end OAI.NumberTheory.Langlands.LMS.Completion
