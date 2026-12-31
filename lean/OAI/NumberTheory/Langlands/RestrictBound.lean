module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Restrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense

/-! Reflection of the universal multiplier test. -/

public section
open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frac
variable {k : Type} [CommRing k] {C D : Display k} [IsSite C]
  (F : DisplayMap C D) [IsDense F] {U : D.Patch} {I J : Frac U}

theorem Multiplies.reflect_dense {X : C.Test} {x : U.sections (F.obj X)}
    (h : (I.restrict F).Multiplies (J.restrict F) X x) :
    I.Multiplies J (F.obj X) x := by
  have aux {Z} (f : F.obj Z ⟶ F.obj X) {y} (hy : y ∈ I.on (F.obj Z)) :
      U.pull f x * y ∈ J.on (F.obj Z) := by
    refine J.of_locally ((IsDense.full f).map F ?_)
    rintro Z' g ⟨l,hl⟩ Y u
    rw [← U.pull_pull]
    apply J.pull_mem
    rw [map_mul, U.pull_pull, ← hl, ← U.restrict_pull, ← restrict_on F J Z']
    exact h l (le_restrict_on F _ _ (I.pull_mem _ hy))
  intro Y f y hy
  refine J.of_locally ((F.hit Y).mono ?_)
  rintro W _ ⟨Z,g,l,rfl⟩
  rw [← U.pull_pull]
  apply J.pull_mem
  rw [map_mul, U.pull_pull]
  exact aux _ (I.pull_mem _ hy)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frac

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

variable {k : Type} [CommRing k] {C D : Display k} {P : Type}
  (L : Orders D P) (F : DisplayMap C D)

section
variable [Zero P]

/-- Bounds on the restricted setup reflect back. -/
def Reflects : Prop :=
  ∀ (X : C.Test) (s p x), (L.restrict F).Bound s p X x → L.Bound s p (F.obj X) x

lemma reflects_dense [IsSite C] [IsDense F] : L.Reflects F :=
  fun _ _ _ _ h => ⟨h.fit, Frac.Multiplies.reflect_dense F h.mult⟩

lemma reflects_generated [IsSite C] [IsSite D] [IsSiteMap F]
    (h : ∀ s, (L.M s).LocallyGenerated) : L.Reflects F :=
  fun _ s _ _ hx => ⟨hx.fit, ((h s).restrict_multiplies F _).mp hx.mult⟩

end

variable [AddCommGroup P] [Module ℝ P] {L F}

lemma Reflects.test (h : L.Reflects F) {X s N p e u}
    (hu : (L.restrict F).Test s X N p e u) :
    L.Test s (F.obj X) N p e u :=
  ⟨hu.fit, hu.fit_err, h _ _ _ _ hu.pos, h _ _ _ _ hu.neg⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders
