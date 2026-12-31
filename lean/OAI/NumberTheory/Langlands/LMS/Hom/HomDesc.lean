module

public import OAI.NumberTheory.Langlands.LMS.Hom
public import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.LMS.Rel

/-!
# Isometric descent

Two representations with the same gaps give an embedding out of the first
provided its image generates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Hom

variable {C : Ac} [Tensor C] [Rows C] {b : Bool} {P : LMS C b} {S T : LMS C}

theorem exists_embedding
    (f : P.Hom S) (g : P.Hom T)
    (gen : S.Generates fun {A} x => ∃ y : P A, f y = x)
    (gapEq : ∀ {A} (x y : P A), gap (f x) (f y) = gap (g x) (g y)) :
    ∃ e : S.Embedding T, ∀ {A} (x : P A), e (f x) = g x := by
  let R : S.Rel T := {
    has := fun {A} x y => ∃ z : P A, f z = x ∧ g z = y
    zero A := ⟨_, f.map_zero A, g.map_zero A⟩
    act := by
      rintro _ _ _ _ ⟨x,rfl,rfl⟩ i
      exact ⟨_, f.map_act i x, g.map_act i x⟩
    shift := by
      rintro _ _ _ ⟨x,rfl,rfl⟩ t
      exact ⟨_, f.map_shift x t, g.map_shift x t⟩
    sum := by
      rintro _ _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩ h
      exact ⟨_, f.map_sum h x y, g.map_sum h x y⟩
    mul := by
      rintro _ _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
      exact ⟨_, f.map_mul x y, g.map_mul x y⟩
  }
  have hi : R.Isometric := by
    rintro _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    rw [dist_eq_d₂, dist_eq_d₂]
    simp only [d₂, ← map_shift, gapEq]
  obtain ⟨e, he, -⟩ := hi.embedding (by
    intro F h
    refine gen F ?_
    rintro A _ ⟨x, rfl⟩
    exact h ⟨_, _, rfl, rfl⟩)
  exact ⟨e, fun x => he ⟨x, rfl, rfl⟩⟩

theorem exists_embedding_of_dense
    (f : P.Hom S) (g : P.Hom T)
    (dense : ∀ A, DenseRange (f.toFun (A := A)))
    (gapEq : ∀ {A} (x y : P A), gap (f x) (f y) = gap (g x) (g y)) :
    ∃ e : S.Embedding T, ∀ {A} (x : P A), e (f x) = g x :=
  exists_embedding f g (fun F h A => fun x =>
    (dense A).induction_on x (F.closed A) (fun y => h ⟨y,rfl⟩)) gapEq

end OAI.NumberTheory.Langlands.LMS.Hom

namespace OAI.NumberTheory.Langlands.LMS.Hom

universe u

variable {C D E : Ac.{u}} [Tensor C] [Rows C] [Tensor D] [Rows D] [Tensor E] [Rows E]
  {a b c : Bool}

def pull {S : LMS D b} {T : LMS D c} (e : S.Hom T) (F : RowFun C D) :
    (S.pull F).Hom (T.pull F) where
  toFun x := e x
  map_zero A := e.map_zero _
  map_act _ _ := e.map_act _ _
  map_shift _ _ := e.map_shift _ _
  map_sum h x y := by rw [pull_sum, e.map_act, e.map_sum]; rfl
  map_mul x y := by rw [pull_mul, e.map_act, e.map_mul]; rfl
  map_sup _ _ := e.map_sup _ _
  map_inf _ _ := e.map_inf _ _

def trans {S : LMS C a} {T : LMS C b} {U : LMS C c} (e : S.Hom T) (g : T.Hom U) : S.Hom U where
  toFun x := g (e x)
  map_zero A := by rw [e.map_zero, g.map_zero]
  map_act _ _ := by rw [e.map_act, g.map_act]
  map_shift _ _ := by rw [e.map_shift, g.map_shift]
  map_sum h x y := by rw [e.map_sum, g.map_sum]
  map_mul x y := by rw [e.map_mul, g.map_mul]
  map_sup _ _ := by rw [e.map_sup, g.map_sup]
  map_inf _ _ := by rw [e.map_inf, g.map_inf]

variable {S : LMS C a} {T : LMS D b} {U : LMS E c} {F : RowFun C D} {G : RowFun D E}

def transPull (e : S.Hom (T.pull F)) (g : T.Hom (U.pull G)) : S.Hom (U.pull (F.seq G)) :=
  (e.trans (g.pull F)).trans (U.pullSeq F G).toHom

theorem transPull_apply (e : S.Hom (T.pull F)) (g : T.Hom (U.pull G)) {A} (x : S A) :
    e.transPull g x = g (A := F.row A) (e x) := rfl

end OAI.NumberTheory.Langlands.LMS.Hom
