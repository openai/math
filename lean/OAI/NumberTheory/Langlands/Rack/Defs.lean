module

public import OAI.NumberTheory.Langlands.JensenTest.Test
public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Joint Jensen tests on racks

Following Paper 7 joint tests (`period-analytics`, Definition "Joint tests").
Here we quantify over all words in the generators with fixed inputs,
tensors, direct sums, shifts and relabelings; everything lives in a
single local metric system. A single scalar test suffices.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Rack

variable {C : Ac} [Tensor C] [Rows C]

/-- A collection of generators, i.e. points in the LMS, parametrized by `Ω`. -/
abbrev Gens (S : LMS C) (Ω : Type*) := ∀ A : Row C, Set (Ω → S A)

variable {Ω : Type*}

/-- Monomials that we use for testing. -/
inductive Word (H : (Ω → ℝ) → Prop) (S : LMS C) (g : Gens S Ω) :
    ∀ {A : Row C}, (Ω → S A) → Prop
  | var {A} {x} (hx : x ∈ g A) : Word H S g x
  | const {A} (z : S A) : Word H S g (fun _ ↦ z)
  | act {A B} (e : Row.Iso A B) {x} (hx : Word H S g x) :
      Word H S g (fun s ↦ S.act e (x s))
  | sum {A B} (h : Row.Same A B) {x y} (hx : Word H S g x) (hy : Word H S g y) :
      Word H S g (fun s ↦ S.sum h (x s) (y s))
  | mul {A B} {x : Ω → S A} {y : Ω → S B} (hx : Word H S g x) (hy : Word H S g y) :
      Word H S g (fun s ↦ S.mul (x s) (y s))
  | shift {A} {h} (hh : H h) {x : Ω → S A} (hx : Word H S g x) :
      Word H S g (fun s ↦ shift (x s) (h s))

/-- Words allowing shifts in the specified test. -/
abbrev In (J : JensenTest Ω) (S : LMS C) (g : Gens S Ω) {A} (x : Ω → S A) : Prop :=
  Word (· ∈ J.h) S g x

/-- Joint Jensen inequalities. The valuation has equality,
and directed gaps to any fixed tester are subharmonic. -/
structure Joint (J : JensenTest Ω) (S : LMS C) (g : Gens S Ω) : Prop where
  bounded {A} {x} : x ∈ g A → HasBound x
  rank {A} {x} : x ∈ g A → J.source (fun s ↦ rk (x s)) = rk (x J.center)
  test {A} {x : Ω → S A} (hx : In J S g x) (z : S A) :
    gap (x J.center) z ≤ J.source (fun s ↦ gap (x s) z)

variable {J : JensenTest Ω} {S : LMS C} {g g' : Gens S Ω} {A : Row C}

lemma Word.subst {H : (Ω → ℝ) → Prop}
    {x : Ω → S A} (hx : Word H S g x)
    (h : ∀ {A} {y}, y ∈ g A → Word H S g' y) : Word H S g' x := by
  induction hx with
  | var hy => exact h hy
  | const z => exact .const z
  | act e _ ih => exact .act e ih
  | sum a _ _ ix iy => exact .sum a ix iy
  | mul _ _ ix iy => exact .mul ix iy
  | shift hh _ ih => exact .shift hh ih

lemma Joint.mono (j : Joint J S g) (h : g' ≤ g) : Joint J S g' where
  bounded hx := j.bounded (h _ hx)
  rank hx := j.rank (h _ hx)
  test hx := j.test (hx.subst (fun hy ↦ .var (h _ hy)))

end OAI.NumberTheory.Langlands.Rack
