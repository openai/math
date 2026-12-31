module

public import OAI.NumberTheory.Langlands.BoxBook

/-!
# Plain (marker-independent) matrices

At a stage, a ring endomorphism projects to the plain part. We call a
matrix plain if it is unchanged under the projection. On plain idempotents
there is agreement between books, regardless of layout.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix

variable {I A B J R : Type*} [Ring R]

/-- A matrix is plain if its entries are fixed by the plain projection. -/
def Plain (f : R →+* R) (x : Matrix I A R) : Prop := x.map f = x

/-- Two books agree on the plain part. -/
structure MatchPlain (f : R →+* R)
    {S : Type*} [Dist S] [Zero S] [Fintype I]
    (P Q : SplitBook (Matrix I I R) S) : Prop where
  pos : ∀ {x}, Plain f x → IsIdempotentElem x → P.pos x = Q.pos x
  neg : ∀ {x}, Plain f x → IsIdempotentElem x → P.neg x = Q.neg x

namespace Plain

variable {f : R →+* R} {x y : Matrix I A R}

theorem entry (hx : Plain f x) (i j) : f (x i j) = x i j :=
  congrArg (fun m => m i j) hx

theorem mk (h : ∀ i j, f (x i j) = x i j) : Plain f x := Matrix.ext h

theorem zero : Plain f (0 : Matrix I A R) := mk fun _ _ => map_zero _

theorem one [DecidableEq I] : Plain f (1 : Matrix I I R) := by
  apply mk
  simp [Matrix.one_apply, apply_ite f]

theorem add (hx : Plain f x) (hy : Plain f y) : Plain f (x + y) := by
  apply mk
  simp [hx.entry, hy.entry]

theorem neg (hx : Plain f x) : Plain f (-x) := by
  apply mk
  simp [hx.entry]

theorem sub (hx : Plain f x) (hy : Plain f y) : Plain f (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul [Fintype A] {z : Matrix A B R} (hx : Plain f x) (hz : Plain f z) :
    Plain f (x * z) := by
  apply mk
  simp [Matrix.mul_apply, hx.entry, hz.entry]

variable [DecidableEq I]

theorem inc (a : A ↪ I) : Plain f (inc a) := map_inc ..

theorem prj (a : A ↪ I) : Plain f (prj a) := map_prj ..

variable [Fintype A]

theorem zone (a : A ↪ I) : Plain f (zone a) := (inc _).mul (prj _)

theorem paste [Fintype B] [DecidableEq J]
    {z : Matrix A B R} (hz : Plain f z) (a : A ↪ I) (b : B ↪ J) :
    Plain f (paste a b z) := ((inc _).mul hz).mul (prj _)

variable [Fintype I]

theorem box {z : Matrix A A R} (hz : Plain f z) (a : A ↪ I) :
    Plain f (box a z) := hz.paste ..

theorem unit_inv {u : (Matrix I I R)ˣ} (hu : Plain f u.val) :
    Plain f (u⁻¹).val := by
  change f.mapMatrix u.val = u.val at hu
  change f.mapMatrix (u⁻¹).val = _
  rw [← u.mul_left_inj]
  rw [Units.inv_mul]
  conv_lhs =>
    arg 2
    rw [← hu]
  rw [← map_mul, Units.inv_mul, map_one]

end Plain

namespace MatchPlain

variable {f : R →+* R} {S : Type*} [Dist S] [Zero S] [Fintype I]
  {P Q : SplitBook (Matrix I I R) S}

theorem refl : MatchPlain f P P := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable [Fintype A] [DecidableEq I]

theorem pzone (h : MatchPlain f P Q) (a : A ↪ I) :
    P.pos (zone a) = Q.pos (zone a) := h.pos (.zone _) (zone_idem _)

theorem nzone (h : MatchPlain f P Q) (a : A ↪ I) :
    P.neg (zone a) = Q.neg (zone a) := h.neg (.zone _) (zone_idem _)

end MatchPlain

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
