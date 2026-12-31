module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frac.FracColon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Expand

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


noncomputable section

variable {k : Type} [CommRing k] {D : Display k}
variable {U V W : D.Patch}
variable {X Y Z : D.Test}

namespace Display.Patch

variable (U)

/-- Pointwise fractional submodule ambient type. -/
abbrev At (X : D.Test) := Submodule X.base.unop (U.sections X)

variable {M N : U.At X}

/-- Semilinear version of the pullback. -/
def pullLinear (f : Y ⟶ X) :
    U.sections X →ₛₗ[(coeff (baseMap f)).toRingHom] U.sections Y where
  toFun := U.pull f
  map_add' := map_add _
  map_smul' := U.pull_smul f

/-- Pointwise span of images. -/
def extend (f : Y ⟶ X) (M : U.At X) : U.At Y :=
  expand _ (U.pull f) M

theorem extend_mono (f : Y ⟶ X) (h : M ≤ N) : U.extend f M ≤ U.extend f N :=
  expand_mono _ _ h

theorem extend_le {f : Y ⟶ X} {P : U.At Y} :
    U.extend f M ≤ P ↔ ∀ x ∈ M, U.pull f x ∈ P :=
  expand_le

theorem mem_extend (f : Y ⟶ X) {x} (hx : x ∈ M) :
    U.pull f x ∈ U.extend f M :=
  mem_expand _ _ hx

@[simp] theorem extend_id (M : U.At X) : U.extend (𝟙 X) M = M := by
  have h : ⇑(U.pull (𝟙 X)) = fun x => x := funext (U.pull_id)
  rw [extend, h, expand_id]

theorem extend_extend (g : Z ⟶ Y) (f : Y ⟶ X) (M : U.At X) :
    U.extend g (U.extend f M) = U.extend (g ≫ f) M := by
  refine (expand_expand (U.pull f) (U.pullLinear g) M).trans ?_
  exact congrArg (expand _ · M) (funext (U.pull_pull g f))

theorem extend_mul (f : Y ⟶ X) (M N : U.At X) :
    U.extend f (M * N) = U.extend f M * U.extend f N :=
  expand_mul _ _ _ _

@[simp] theorem extend_one (f : Y ⟶ X) : U.extend f 1 = 1 :=
  expand_one _ _ _ (U.pull_algebraMap f)

/-- Sheaf span. -/
def loc (f : Y ⟶ X) (M : U.At X) : U.At Y where
  carrier := { y | Locally Y fun _ g => U.pull g y ∈ U.extend (g ≫ f) M }
  zero_mem' := Locally.all (by simp)
  add_mem' hx hy := (Locally.and hx hy).mono fun _ g h => by
    rw [map_add]
    exact Submodule.add_mem _ h.1 h.2
  smul_mem' _ _ hx := Locally.mono hx fun _ g h => by
    rw [U.pull_smul]
    exact Submodule.smul_mem _ _ h

theorem mem_loc {f : Y ⟶ X} {y} :
    y ∈ U.loc f M ↔ Locally Y (fun _ g => U.pull g y ∈ U.extend (g ≫ f) M) :=
  .rfl

theorem extend_le_loc (f : Y ⟶ X) (M : U.At X) :
    U.extend f M ≤ U.loc f M := by
  intro y hy
  refine Locally.all fun _ g => ?_
  rw [← U.extend_extend]
  exact U.mem_extend _ hy

theorem loc_mono (f : Y ⟶ X) (h : M ≤ N) : U.loc f M ≤ U.loc f N :=
  fun _ hy => Locally.mono hy fun _ _ h' => U.extend_mono _ h h'

theorem loc_of_locally {f : Y ⟶ X} {y}
    (h : Locally Y (fun _ g => U.pull g y ∈ U.loc (g ≫ f) M)) : y ∈ U.loc f M :=
  h.bind fun _ _ h' => Locally.mono h' fun _ _ he => by rwa [Category.assoc, ← U.pull_pull]

theorem pull_mem_loc {f : Y ⟶ X} (g : Z ⟶ Y) {y} (hy : y ∈ U.loc f M) :
    U.pull g y ∈ U.loc (g ≫ f) M :=
  (Locally.pull hy g).mono fun _ _ h => by rwa [U.pull_pull, ← Category.assoc]

theorem loc_extend (g : Z ⟶ Y) (f : Y ⟶ X) (M : U.At X) :
    U.loc g (U.extend f M) = U.loc (g ≫ f) M := by
  apply Submodule.ext
  intro z
  simp only [mem_loc, U.extend_extend, Category.assoc]

theorem loc_loc (g : Z ⟶ Y) (f : Y ⟶ X) (M : U.At X) :
    U.loc g (U.loc f M) = U.loc (g ≫ f) M := by
  apply le_antisymm
  · intro z hz
    refine U.loc_of_locally (Locally.mono hz fun W i h => ?_)
    have : U.extend (i ≫ g) (U.loc f M) ≤ U.loc ((i ≫ g) ≫ f) M :=
      U.extend_le.mpr fun _ h => U.pull_mem_loc _ h
    rw [← Category.assoc]
    exact this h
  · rw [← U.loc_extend]
    exact U.loc_mono g (U.extend_le_loc f M)

theorem loc_mul_le (f : Y ⟶ X) (M N : U.At X) :
    U.loc f M * U.loc f N ≤ U.loc f (M * N) :=
  Submodule.mul_le.mpr fun _ hx _ hy =>
    (Locally.and hx hy).mono fun _ _ h => by
      rw [map_mul, U.extend_mul]
      exact Submodule.mul_mem_mul h.1 h.2

end Display.Patch

namespace Frac

/-- Generated on the slice over `X` by `M`. -/
structure Generated (I : Frac U) {X : D.Test} (M : U.At X) : Prop where
  le : M ≤ I.on X
  gen {Y : D.Test} (f : Y ⟶ X) : I.on Y ≤ U.loc f M

/-- Generated on the slice by sections at `X`. -/
def GeneratedAt (I : Frac U) (X : D.Test) : Prop :=
  I.Generated (I.on X)

/-- Locally generated fractional ideal. -/
def LocallyGenerated (I : Frac U) : Prop :=
  ∀ X, Locally X (fun Y _ => I.GeneratedAt Y)

variable {I J : Frac U} {M N : U.At X}

theorem extend_le (f : Y ⟶ X) (h : M ≤ I.on X) : U.extend f M ≤ I.on Y :=
  U.extend_le.mpr fun _ hx => I.pull_mem f (h hx)

theorem loc_le (f : Y ⟶ X) (h : M ≤ I.on X) : U.loc f M ≤ I.on Y :=
  fun _ hy => I.of_locally (Locally.mono hy fun _ _ h' => extend_le _ h h')

namespace Generated

theorem on_eq (h : I.Generated M) (f : Y ⟶ X) :
    I.on Y = U.loc f M :=
  le_antisymm (h.gen f) (loc_le f h.le)

theorem generatedAt (h : I.Generated M) : I.GeneratedAt X where
  le := le_rfl
  gen f := (h.gen f).trans (U.loc_mono f h.le)

theorem only (h : I.Generated M) (e : M ≤ J.on X) (f : Y ⟶ X) :
    I.on Y ≤ J.on Y :=
  (h.gen f).trans (loc_le f e)

theorem extend (h : I.Generated M) (f : Y ⟶ X) :
    I.Generated (U.extend f M) where
  le := extend_le f h.le
  gen g := by rw [U.loc_extend]; exact h.gen _

theorem mul (h : I.Generated M) (h' : J.Generated N) :
    (I * J).Generated (M * N) where
  le := (mul_le_mul' h.le h'.le).trans (mul_le_on_mul I J X)
  gen f := by
    intro y hy
    apply U.loc_of_locally
    exact (mem_mul.mp hy).mono fun _ g hg =>
      ((mul_le_mul' (h.gen (g ≫ f)) (h'.gen _)).trans (U.loc_mul_le _ _ _)) hg

theorem multiplies (h : I.Generated M) {x : U.sections X}
    (hx : ∀ y ∈ M, x * y ∈ J.on X) : I.Multiplies J X x := by
  have step (Y : D.Test) (f : Y ⟶ X) :
      U.extend f M ≤ Submodule.comap (LinearMap.mulLeft _ (U.pull f x)) (J.on Y) :=
    U.extend_le.mpr fun y hy => by
      change U.pull f x * U.pull f y ∈ J.on Y
      rw [← map_mul]
      exact J.pull_mem f (hx y hy)
  intro Y f y hy
  refine J.of_locally (Locally.mono (h.gen f hy) fun _ _ hg => ?_)
  rw [map_mul, U.pull_pull]
  exact step _ _ hg

end Generated

namespace GeneratedAt

theorem generated (h : I.GeneratedAt X) : I.Generated (I.on X) := h

theorem pull (h : I.GeneratedAt X) (f : Y ⟶ X) : I.GeneratedAt Y :=
  (h.generated.extend f).generatedAt

theorem mul (h : I.GeneratedAt X) (h' : J.GeneratedAt X) : (I * J).GeneratedAt X :=
  (h.generated.mul h'.generated).generatedAt

theorem only (h : I.GeneratedAt X) (e : I.on X ≤ J.on X) (f : Y ⟶ X) :
    I.on Y ≤ J.on Y :=
  h.generated.only e f

theorem multiplies (h : I.GeneratedAt X) {x : U.sections X}
    (hx : ∀ y ∈ I.on X, x * y ∈ J.on X) : I.Multiplies J X x :=
  h.generated.multiplies hx

end GeneratedAt

theorem locallyGenerated_of_all (h : ∀ X, I.GeneratedAt X) : I.LocallyGenerated :=
  fun _ => Locally.all fun X _ => h X

end Frac

namespace Display.Eqn

theorem extend_raw (I : D.Eqn) (f : Y ⟶ X) :
    U.extend f (I.raw U X) = I.raw U Y := by
  apply le_antisymm
  · exact U.extend_le.mpr fun _ h => I.stable_raw f h
  · let N := U.extend f (I.raw U X)
    have step :
        I.on Y ≤ N.comap (Algebra.ofId _ _).toLinearMap := by
      rw [← I.map f]
      refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
      change algebraMap _ _ (coeff (baseMap f) a) ∈ N
      rw [← U.pull_algebraMap]
      exact U.mem_extend f (mem_raw.mpr ⟨a, ha, rfl⟩)
    intro y hy
    obtain ⟨_, ha, rfl⟩ := mem_raw.mp hy
    exact step ha

theorem frac_generated (I : D.Eqn) (U : D.Patch) (X : D.Test) :
    (I.frac U).Generated (I.raw U X) where
  le := I.stable_raw.le_sat X
  gen f := by
    intro y hy
    rw [U.mem_loc]
    simp only [I.extend_raw]
    exact hy

theorem frac_generatedAt (I : D.Eqn) (U : D.Patch) (X : D.Test) :
    (I.frac U).GeneratedAt X :=
  (I.frac_generated U X).generatedAt

theorem frac_multiplies {I : D.Eqn} {J : Frac U} {x : U.sections X} :
    (I.frac U).Multiplies J X x ↔
      ∀ a ∈ I.on X, x * algebraMap _ _ a ∈ J.on X := by
  refine ⟨fun h _ ha => h.mul_mem (mem_frac_of_mem ha), fun h =>
    (I.frac_generated U X).multiplies ?_⟩
  intro y hy
  obtain ⟨_, ha, rfl⟩ := mem_raw.mp hy
  exact h _ ha

end Display.Eqn

theorem Frac.generatedAt_one (U : D.Patch) (X : D.Test) :
    (1 : Frac U).GeneratedAt X := by
  rw [← Display.Eqn.frac_one]
  exact Display.Eqn.frac_generatedAt ..

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
