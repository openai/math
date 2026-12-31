module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frac

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


noncomputable section

variable {k : Type} [CommRing k] {D : Display k}
variable {U V W : D.Patch}
variable {X Y Z : D.Test}

namespace Display.Eqn

/-- Pointwise image. -/
def raw (I : D.Eqn) (U : D.Patch) : Frac.Family U := fun X =>
  Submodule.map (Algebra.ofId _ _).toLinearMap (I.on X)

theorem mem_raw {I : D.Eqn} {x : U.sections X} :
    x ∈ I.raw U X ↔ ∃ a ∈ I.on X, algebraMap _ _ a = x :=
  Submodule.mem_map

theorem stable_raw (I : D.Eqn) : Frac.Stable (I.raw U) := by
  intro X Y f y h
  obtain ⟨a, ha, rfl⟩ := mem_raw.mp h
  rw [mem_raw, U.pull_algebraMap, ← I.map f]
  exact ⟨_, Ideal.mem_map_of_mem _ ha, rfl⟩

/-- Image as a fractional ideal. -/
def frac (I : D.Eqn) (U : D.Patch) : Frac U :=
  Frac.sat (I.raw U)

theorem mem_frac {I : D.Eqn} {x : U.sections X} :
    x ∈ (I.frac U).on X ↔
      Locally X (fun Y f => ∃ a ∈ I.on Y, algebraMap _ _ a = U.pull f x) := by
  simp only [frac, Frac.mem_sat, mem_raw]

theorem mem_frac_of_mem {I : D.Eqn} {a : X.base.unop} (h : a ∈ I.on X) :
    algebraMap _ _ a ∈ (I.frac U).on X :=
  I.stable_raw.le_sat X (mem_raw.mpr ⟨a, h, rfl⟩)

theorem frac_le {I : D.Eqn} {J : Frac U} :
    I.frac U ≤ J ↔ ∀ X, ∀ a ∈ I.on X, algebraMap _ _ a ∈ J.on X := by
  refine ⟨fun h X _ ha => h X (mem_frac_of_mem ha), fun h => Frac.sat_le ?_⟩
  intro X x hx
  obtain ⟨_, ha, rfl⟩ := mem_raw.mp hx
  exact h X _ ha

theorem frac_mono {I J : D.Eqn} (h : I ≤ J) : I.frac U ≤ J.frac U :=
  Frac.sat_mono (fun X => Submodule.map_mono (h X))

theorem raw_one : (1 : D.Eqn).raw U = 1 := funext fun _ => Submodule.map_one _

theorem raw_mul (I J : D.Eqn) : (I * J).raw U = I.raw U * J.raw U :=
  funext fun _ => Submodule.map_mul _ _ _

@[simp] theorem frac_one : (1 : D.Eqn).frac U = 1 := congrArg Frac.sat raw_one

theorem frac_top : (⊤ : D.Eqn).frac U = 1 := by rw [← one_eq_top, frac_one]

theorem frac_mul (I J : D.Eqn) : (I * J).frac U = I.frac U * J.frac U := by
  rw [frac, raw_mul, Frac.sat_mul I.stable_raw J.stable_raw]
  rfl

theorem frac_le_one (I : D.Eqn) : I.frac U ≤ 1 := by
  rw [← frac_top]
  exact frac_mono le_top

end Display.Eqn

namespace Frac

variable (h : V ≤ U)

/-- Pointwise image on shrinking the patch. -/
def rawImage (M : Family U) : Family V :=
  fun X => (M X).map (Reg.res (h X)).toLinearMap

theorem mem_rawImage {M : Family U} {x : V.sections X} :
    x ∈ rawImage h M X ↔ ∃ y ∈ M X, Reg.res (h X) y = x :=
  Submodule.mem_map

theorem rawImage_mono : Monotone (rawImage h) :=
  fun _ _ e X => Submodule.map_mono (e X)

theorem Stable.rawImage {M : Family U} (hm : Stable M) : Stable (Frac.rawImage h M) := by
  intro X Y f y hy
  obtain ⟨a, ha, rfl⟩ := (mem_rawImage h).mp hy
  exact (mem_rawImage h).mpr ⟨_, hm f ha, (V.pull_res h f a).symm⟩

/-- Image on shrinking the patch. -/
def image (I : Frac U) (h : V ≤ U) : Frac V :=
  sat (rawImage h I.on)

variable {I I' : Frac U}

theorem mem_image {x : V.sections X} :
    x ∈ (I.image h).on X ↔
      Locally X (fun Y f => ∃ y ∈ I.on Y, Reg.res (h Y) y = V.pull f x) := by
  simp only [image, mem_sat, mem_rawImage]

theorem res_mem_image {x : U.sections X} (hx : x ∈ I.on X) :
    Reg.res (h X) x ∈ (I.image h).on X :=
  (I.stable.rawImage h).le_sat X ((mem_rawImage h).mpr ⟨x, hx, rfl⟩)

theorem image_mono (e : I ≤ I') : I.image h ≤ I'.image h :=
  sat_mono (rawImage_mono h e)

theorem image_le {J : Frac V} :
    I.image h ≤ J ↔ ∀ X, ∀ x ∈ I.on X, Reg.res (h X) x ∈ J.on X := by
  refine ⟨fun e X _ hx => e X (res_mem_image h hx), fun e => sat_le ?_⟩
  intro X y hy
  obtain ⟨_, hx, rfl⟩ := (mem_rawImage h).mp hy
  exact e X _ hx

theorem image_sat {M : Family U} (hm : Stable M) :
    (sat M).image h = sat (rawImage h M) := by
  refine le_antisymm ((image_le h).mpr ?_) (sat_mono (rawImage_mono h hm.le_sat))
  intro X x hx
  rw [mem_sat] at hx ⊢
  exact hx.mono fun Y f hy => (mem_rawImage h).mpr ⟨_, hy, (V.pull_res h f x).symm⟩

@[simp] theorem image_one : (1 : Frac U).image h = 1 := by
  rw [one_def, image_sat h stable_one, one_def]
  exact congrArg sat (funext fun _ => Submodule.map_one _)

theorem image_mul (I I' : Frac U) :
    (I * I').image h = I.image h * I'.image h := by
  rw [mul_def, image_sat h (I.stable.mul I'.stable), image, image,
    ← sat_mul (I.stable.rawImage h) (I'.stable.rawImage h)]
  exact congrArg sat (funext fun _ => Submodule.map_mul _ _ _)

@[simp] theorem image_refl (I : Frac U) : I.image le_rfl = I := by
  apply le_antisymm
  · rw [image_le]
    simp
  · intro X x hx
    simpa using res_mem_image le_rfl hx

theorem image_image (I : Frac U) (h' : W ≤ V) :
    (I.image h).image h' = I.image (h'.trans h) := by
  change (sat (rawImage h I.on)).image h' = _
  rw [image_sat h' (I.stable.rawImage h)]
  refine congrArg sat (funext fun X => ?_)
  apply Submodule.ext
  intro x
  simp only [mem_rawImage]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, (Reg.res_res _ _ _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, Reg.res_res _ _ _⟩

@[simp] theorem image_frac (I : D.Eqn) :
    (I.frac U).image h = I.frac V := by
  rw [Display.Eqn.frac, image_sat h I.stable_raw]
  refine congrArg sat (funext fun X => ?_)
  apply Submodule.ext
  intro x
  simp only [mem_rawImage, Display.Eqn.mem_raw]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by simp⟩

end Frac

namespace Frac

variable {E : Display k} (F : DisplayMap D E)
variable {V : E.Patch}

theorem Stable.restrict {M : Family V} (hm : Stable M) :
    Stable (U := V.restrict F) (fun X => M (F.obj X)) := by
  intro X Y f y hy
  rw [V.restrict_pull]
  exact hm _ hy

/-- Restriction. We saturate, though for site maps this will not change the result. -/
def restrict (I : Frac V) (F : DisplayMap D E) : Frac (V.restrict F) :=
  sat (fun X => I.on (F.obj X))

variable {I I' : Frac V}

theorem mem_restrict {x : (V.restrict F).sections X} :
    x ∈ (I.restrict F).on X ↔
      Locally X (fun Y f => V.pull (F.map f) x ∈ I.on (F.obj Y)) := by
  simp only [restrict, mem_sat, V.restrict_pull]

theorem le_restrict_on (I : Frac V) (X : D.Test) :
    I.on (F.obj X) ≤ (I.restrict F).on X :=
  (I.stable.restrict F).le_sat X

theorem restrict_mono (e : I ≤ I') : I.restrict F ≤ I'.restrict F :=
  sat_mono (fun X => e (F.obj X))

theorem restrict_le {J : Frac (V.restrict F)} :
    I.restrict F ≤ J ↔ ∀ X, I.on (F.obj X) ≤ J.on X :=
  (I.stable.restrict F).sat_le_iff

end Frac

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
