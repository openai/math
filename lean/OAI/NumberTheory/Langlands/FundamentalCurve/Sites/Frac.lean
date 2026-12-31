module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PatchReg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Locally

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


/-!
# Fractional ideals

An arbitrary fractional ideal is a subsheaf of regular functions on a patch,
an O-submodule. Product is by local span. We use saturated families (membership
is local) for the subsheaves.
-/

noncomputable section

variable {k : Type} [CommRing k] {D : Display k}
variable {U V W : D.Patch}
variable {X Y Z : D.Test}

/-- Fractional ideal along a patch's deleted locus. -/
structure Frac (U : D.Patch) where
  on (X : D.Test) : Submodule X.base.unop (U.sections X)
  pull_mem {X Y : D.Test} (f : X ⟶ Y) {y} : y ∈ on Y → U.pull f y ∈ on X
  of_locally {X : D.Test} {x : U.sections X} :
    Locally X (fun Y f => U.pull f x ∈ on Y) → x ∈ on X

namespace Frac

abbrev Family (U : D.Patch) := ∀ X : D.Test, Submodule X.base.unop (U.sections X)

@[ext] theorem ext {I J : Frac U} (h : ∀ X, I.on X = J.on X) : I = J := by
  cases I; cases J; cases funext h; rfl

theorem on_injective : Function.Injective (on (U := U)) := fun _ _ h => ext (congrFun h)

instance : PartialOrder (Frac U) := PartialOrder.lift on on_injective

theorem le_iff {I J : Frac U} : I ≤ J ↔ ∀ X, I.on X ≤ J.on X := .rfl

def Stable (M : Family U) : Prop :=
  ∀ ⦃X Y : D.Test⦄ (f : X ⟶ Y) ⦃y⦄, y ∈ M Y → U.pull f y ∈ M X

theorem stable (I : Frac U) : Stable I.on :=
  fun _ _ f _ h => I.pull_mem f h

/-- Saturation of a (usually stable) family. -/
def sat (M : Family U) : Frac U where
  on X := {
    carrier := { x | Locally X fun Y f => U.pull f x ∈ M Y }
    zero_mem' := Locally.all (by simp)
    add_mem' {x y} hx hy := (Locally.and hx hy).mono (by
      intro Y f h
      rw [map_add]
      exact (M Y).add_mem h.1 h.2)
    smul_mem' a x hx := Locally.mono hx (by
      intro Y f h
      rw [U.pull_smul]
      exact (M Y).smul_mem _ h) }
  pull_mem f _ h := (Locally.pull h f).mono (by
    intro Y g hg
    rwa [U.pull_pull])
  of_locally h := h.bind (by
    intro Y f hf
    exact Locally.mono hf fun _ g hg => by rwa [U.pull_pull] at hg)

theorem mem_sat {M : Family U} {x : U.sections X} :
    x ∈ (sat M).on X ↔ Locally X (fun Y f => U.pull f x ∈ M Y) := .rfl

theorem sat_le {M : Family U} {I : Frac U} (h : M ≤ I.on) : sat M ≤ I :=
  fun _ _ hx => I.of_locally ((mem_sat.mp hx).mono fun _ _ hx => h _ hx)

theorem sat_mono : Monotone (sat (U := U)) :=
  fun _ _ h _ _ hx => mem_sat.mpr ((mem_sat.mp hx).mono fun _ _ hx => h _ hx)

variable {M N : Family U}

theorem Stable.le_sat (h : Stable M) : M ≤ (sat M).on :=
  fun _ _ hx => mem_sat.mpr (Locally.all fun _ f => h f hx)

theorem Stable.sat_le_iff (h : Stable M) {I : Frac U} :
    sat M ≤ I ↔ M ≤ I.on :=
  ⟨fun h' => h.le_sat.trans h', sat_le⟩

@[simp] theorem sat_on (I : Frac U) : sat I.on = I :=
  le_antisymm (sat_le le_rfl) I.stable.le_sat

theorem stable_one : Stable (1 : Family U) := by
  intro X Y f y h
  obtain ⟨a, rfl⟩ := Submodule.mem_one.mp h
  exact Submodule.mem_one.mpr ⟨_, (U.pull_algebraMap f a).symm⟩

theorem Stable.mul (h : Stable M) (h' : Stable N) : Stable (M * N) := by
  intro X Y f y hy
  change _ ∈ M Y * N Y at hy
  refine Submodule.mul_induction_on (C := fun y => U.pull f y ∈ (M * N) X) hy ?_ ?_
  · intro x hx y hy
    rw [map_mul]
    exact Submodule.mul_mem_mul (h f hx) (h' f hy)
  · intro x y hx hy
    rw [map_add]
    exact ((M * N) X).add_mem hx hy

instance : One (Frac U) := ⟨sat 1⟩
instance : Mul (Frac U) := ⟨fun I J => sat (I.on * J.on)⟩

theorem one_def : (1 : Frac U) = sat 1 := rfl

theorem mul_def (I J : Frac U) : I * J = sat (I.on * J.on) := rfl

theorem one_le_on_one (X : D.Test) : 1 ≤ (1 : Frac U).on X :=
  stable_one.le_sat X

theorem algebraMap_mem_one (a : X.base.unop) : algebraMap _ _ a ∈ (1 : Frac U).on X :=
  one_le_on_one X (Submodule.mem_one.mpr ⟨a, rfl⟩)

variable {I J K : Frac U} {x y : U.sections X}

theorem mem_one :
    x ∈ (1 : Frac U).on X ↔ Locally X (fun _ f => U.pull f x ∈ (1 : Family U) _) :=
  .rfl

theorem mul_le_on_mul (I J : Frac U) (X : D.Test) :
    I.on X * J.on X ≤ (I * J).on X :=
  (I.stable.mul J.stable).le_sat X

theorem mul_mem_mul (hx : x ∈ I.on X) (hy : y ∈ J.on X) : x * y ∈ (I * J).on X :=
  mul_le_on_mul _ _ _ (Submodule.mul_mem_mul hx hy)

theorem mem_mul :
    x ∈ (I * J).on X ↔ Locally X (fun Y f => U.pull f x ∈ I.on Y * J.on Y) :=
  .rfl

theorem mul_le :
    I * J ≤ K ↔ ∀ X, ∀ x ∈ I.on X, ∀ y ∈ J.on X, x * y ∈ K.on X :=
  (I.stable.mul J.stable).sat_le_iff.trans (forall_congr' fun _ => Submodule.mul_le)

theorem sat_mul_sat_le : sat M * sat N ≤ sat (M * N) := by
  rw [mul_le]
  intro X x hx y hy
  exact mem_sat.mpr (((mem_sat.mp hx).and (mem_sat.mp hy)).mono fun Y f h => by
    rw [map_mul]
    exact Submodule.mul_mem_mul h.1 h.2)

theorem sat_mul (h : Stable M) (h' : Stable N) :
    sat (M * N) = sat M * sat N :=
  le_antisymm (sat_mono (mul_le_mul' h.le_sat h'.le_sat)) sat_mul_sat_le

instance : CommMonoid (Frac U) where
  mul_one I := by
    have h := (sat_mul I.stable stable_one).symm
    rwa [mul_one, sat_on] at h
  one_mul I := by
    have h := (sat_mul stable_one I.stable).symm
    rwa [one_mul, sat_on] at h
  mul_comm I J := congrArg sat (mul_comm I.on J.on)
  mul_assoc I J K := by
    conv => lhs; rw [mul_def I J, ← sat_on K,
      ← sat_mul (I.stable.mul J.stable) K.stable]
    conv => rhs; rw [mul_def J K, ← sat_on I,
      ← sat_mul I.stable (J.stable.mul K.stable)]
    rw [mul_assoc]

instance : IsOrderedMonoid (Frac U) where
  mul_le_mul_left I J h _ := sat_mono (mul_le_mul' (show I.on ≤ J.on from h) le_rfl)

end Frac

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
