module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracMap

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


noncomputable section

variable {k : Type} [CommRing k] {D : Display k}
variable {U V W : D.Patch}
variable {X Y Z : D.Test}

namespace Frac

/-- Multiplication into a target fractional ideal, on the whole slice. -/
def Multiplies (I J : Frac U) (X : D.Test) (x : U.sections X) : Prop :=
  ∀ ⦃Y : D.Test⦄ (f : Y ⟶ X), ∀ ⦃y⦄, y ∈ I.on Y → U.pull f x * y ∈ J.on Y

variable {I I' J J' K : Frac U} {x y : U.sections X}

theorem Multiplies.mul_mem (h : I.Multiplies J X x) (hy : y ∈ I.on X) :
    x * y ∈ J.on X := by
  simpa using h (𝟙 X) hy

theorem Multiplies.pull (h : I.Multiplies J X x) (f : Y ⟶ X) :
    I.Multiplies J Y (U.pull f x) := by
  intro Z g z hz
  rw [U.pull_pull]
  exact h _ hz

theorem Multiplies.of_locally (h : Locally X (fun Y f => I.Multiplies J Y (U.pull f x))) :
    I.Multiplies J X x := by
  intro Y f y hy
  apply J.of_locally
  refine (h.pull f).mono fun Z g hg => ?_
  rw [map_mul, U.pull_pull]
  exact hg.mul_mem (I.pull_mem g hy)

/-- Colon fractional ideal. -/
def colon (J I : Frac U) : Frac U where
  on X := {
    carrier := {x | I.Multiplies J X x}
    zero_mem' := by
      intro Y f y _
      simp
    add_mem' := by
      intro x x' h h' Y f y hy
      rw [map_add, add_mul]
      exact (J.on Y).add_mem (h f hy) (h' f hy)
    smul_mem' := by
      intro a x h Y f y hy
      rw [U.pull_smul, smul_mul_assoc]
      exact (J.on Y).smul_mem _ (h f hy) }
  pull_mem f _ h := Multiplies.pull h f
  of_locally h := Multiplies.of_locally h

theorem mem_colon : x ∈ (J.colon I).on X ↔ I.Multiplies J X x := .rfl

theorem le_colon : K ≤ J.colon I ↔ K * I ≤ J := by
  rw [mul_le]
  exact ⟨fun h _ _ hx _ hy => (mem_colon.mp (h _ hx)).mul_mem hy,
    fun h _ _ hx _ f _ hy => h _ _ (K.pull_mem f hx) _ hy⟩

theorem colon_mul_le (J I : Frac U) : J.colon I * I ≤ J :=
  le_colon.mp le_rfl

theorem colon_mul (J I K : Frac U) : J.colon (I * K) = (J.colon K).colon I := by
  apply eq_of_forall_le_iff
  intro A
  rw [le_colon, le_colon, le_colon, mul_assoc]

@[simp] theorem colon_one (J : Frac U) : J.colon 1 = J :=
  eq_of_forall_le_iff fun _ => by rw [le_colon, mul_one]

theorem Multiplies.of_mem (hx : x ∈ K.on X) (e : K * I ≤ J) :
    I.Multiplies J X x :=
  (le_colon.mpr e) X hx

theorem Multiplies.mono (h : I.Multiplies J X x) (e : I' ≤ I) (e' : J ≤ J') :
    I'.Multiplies J' X x :=
  fun _ f _ hy => e' _ (h f (e _ hy))

theorem Multiplies.one (h : I ≤ J) : I.Multiplies J X 1 := by
  intro Y f y hy
  rw [map_one, one_mul]
  exact h _ hy

theorem Multiplies.mul (h : I.Multiplies J X x) (h' : J.Multiplies K X y) :
    I.Multiplies K X (x * y) := by
  intro Y f z hz
  rw [mul_comm x y, map_mul, mul_assoc]
  exact h' f (h f hz)

theorem Multiplies.mul_right (h : I.Multiplies J X x) (K : Frac U) :
    (I * K).Multiplies (J * K) X x :=
  .of_mem (mem_colon.mpr h) (by
    rw [← mul_assoc]
    exact mul_le_mul' (colon_mul_le _ _) le_rfl)

theorem Multiplies.mul_left (h : I.Multiplies J X x) (K : Frac U) :
    (K * I).Multiplies (K * J) X x := by
  rw [mul_comm K I, mul_comm K J]
  exact h.mul_right K

theorem Multiplies.mul_both (h : I.Multiplies J X x) (h' : I'.Multiplies J' X y) :
    (I * I').Multiplies (J * J') X (x * y) :=
  (h.mul_right I').mul (h'.mul_left J)

theorem Multiplies.image (h : I.Multiplies J X x) (e : V ≤ U) :
    (I.image e).Multiplies (J.image e) X (Reg.res (e X) x) :=
  .of_mem (res_mem_image e (mem_colon.mpr h)) (by
    rw [← image_mul]
    exact image_mono _ (colon_mul_le _ _))

variable {E : Display k} (F : DisplayMap D E) {U : E.Patch}

theorem mul_restrict_le (I J : Frac U) :
    I.restrict F * J.restrict F ≤ (I * J).restrict F :=
  sat_mul_sat_le.trans (sat_mono (fun X => mul_le_on_mul I J (F.obj X)))

theorem Multiplies.restrict {I J : Frac U} {x : U.sections (F.obj X)}
    (h : I.Multiplies J (F.obj X) x) :
    (I.restrict F).Multiplies (J.restrict F) X x :=
  .of_mem (le_restrict_on F _ X (mem_colon.mpr h))
    ((mul_restrict_le _ _ _).trans (restrict_mono F (colon_mul_le _ _)))

end Frac

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
