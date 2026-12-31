module

public import OAI.NumberTheory.Langlands.OC.Mat

/-!
# Admissible matrices

Core closure properties.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.OC

open Filter

/-- The basic closure properties of an admission predicate on varying matrices. -/
structure Admission {s : Scale} {R : Type} [Ring R] (adm : ∀ {X Y : Space s}, Mat X Y R → Prop)
    : Prop where
  grade : ∀ {X Y} {M : Mat X Y R}, adm M → X.grade = Y.grade
  congr : ∀ {X Y} {M N : Mat X Y R}, adm M → (∀ᶠ i in s.U, M i = N i) → adm N
  zero : ∀ {X Y : Space s}, X.grade = Y.grade → adm (0 : Mat X Y R)
  ofFn : ∀ {X Y : Space s}, X.grade = Y.grade →
    ∀ (f : (i : s.ι) → X.basis i → Y.basis i), adm (Mat.ofFn f)
  add : ∀ {X Y} {M N : Mat X Y R}, adm M → adm N → adm (M + N)
  neg : ∀ {X Y} {M : Mat X Y R}, adm M → adm (-M)
  transpose : ∀ {X Y} {M : Mat X Y R}, adm M → adm M.transpose
  seq : ∀ {X Y Z} {M : Mat X Y R} {N : Mat Y Z R}, adm M → adm N → adm (M.seq N)
  tensor : ∀ {X Y Z W} {M : Mat X Y R} {N : Mat Z W R}, adm M → adm N → adm (M.tensor N)

end OAI.NumberTheory.Langlands.OC
