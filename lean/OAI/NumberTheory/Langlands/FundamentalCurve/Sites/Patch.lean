module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.AffOpen

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


noncomputable section

variable {k : Type} [CommRing k] {S T : Aff k}

@[simp] theorem preimage_top (f : S ⟶ T) :
    preimage f ⊤ = ⊤ :=
  map_top (TopologicalSpace.Opens.comap (spaceMap f))

@[simp] theorem preimage_bot (f : S ⟶ T) :
    preimage f ⊥ = ⊥ :=
  map_bot (TopologicalSpace.Opens.comap (spaceMap f))

@[simp] theorem preimage_sup (f : S ⟶ T) (U V : affOpen T) :
    preimage f (U ⊔ V) = preimage f U ⊔ preimage f V :=
  map_sup (TopologicalSpace.Opens.comap (spaceMap f)) _ _

@[simp] theorem preimage_inf (f : S ⟶ T) (U V : affOpen T) :
    preimage f (U ⊓ V) = preimage f U ⊓ preimage f V :=
  map_inf (TopologicalSpace.Opens.comap (spaceMap f)) _ _

namespace Display

variable {D E : Display k}

/-- An open. -/
structure Patch (D : Display k) where
  on (X : D.Test) : affOpen X.base
  map {X Y : D.Test} (f : X ⟶ Y) : preimage (baseMap f) (on Y) = on X

namespace Patch

@[ext] theorem ext {I J : D.Patch} (h : ∀ X, I.on X = J.on X) : I = J := by
  cases I; cases J; cases funext h; rfl

theorem on_injective : Function.Injective (on (D := D)) := fun _ _ h => ext (congrFun h)

instance : PartialOrder D.Patch := PartialOrder.lift on on_injective

theorem le_iff {I J : D.Patch} : I ≤ J ↔ ∀ X, I.on X ≤ J.on X := .rfl

instance : BoundedOrder D.Patch where
  top := ⟨fun _ => ⊤, fun _ => by simp⟩
  bot := ⟨fun _ => ⊥, fun _ => by simp⟩
  le_top _ _ := le_top
  bot_le _ _ := bot_le

instance : Max D.Patch :=
  ⟨fun U V => ⟨fun X => U.on X ⊔ V.on X, fun f => by rw [preimage_sup, U.map f, V.map f]⟩⟩

instance : Min D.Patch :=
  ⟨fun U V => ⟨fun X => U.on X ⊓ V.on X, fun f => by rw [preimage_inf, U.map f, V.map f]⟩⟩

instance : DistribLattice D.Patch :=
  on_injective.distribLattice on .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

/-- Restriction. -/
abbrev restrict (I : E.Patch) (F : DisplayMap D E) : D.Patch where
  on X := I.on (F.obj X)
  map f := by
    have h := I.map (F.map f)
    rw [F.base_map f] at h
    exact h

@[simp] theorem restrict_on (I : E.Patch) (F : DisplayMap D E) (X : D.Test) :
    (I.restrict F).on X = I.on (F.obj X) := rfl

theorem restrict_mono {I J : E.Patch} (h : I ≤ J) (F : DisplayMap D E) :
    I.restrict F ≤ J.restrict F := fun X => h (F.obj X)

@[simp] theorem top_on (X : D.Test) :
    (⊤ : D.Patch).on X = ⊤ := rfl

theorem restrict_top (F : DisplayMap D E) :
    (⊤ : E.Patch).restrict F = ⊤ := rfl

@[simp] theorem bot_on (X : D.Test) :
    (⊥ : D.Patch).on X = ⊥ := rfl

theorem restrict_bot (F : DisplayMap D E) :
    (⊥ : E.Patch).restrict F = ⊥ := rfl

@[simp] theorem sup_on (I J : D.Patch) (X : D.Test) :
    (I ⊔ J).on X = I.on X ⊔ J.on X := rfl

theorem restrict_sup (I J : E.Patch) (F : DisplayMap D E) :
    (I ⊔ J).restrict F = I.restrict F ⊔ J.restrict F := rfl

@[simp] theorem inf_on (I J : D.Patch) (X : D.Test) :
    (I ⊓ J).on X = I.on X ⊓ J.on X := rfl

theorem restrict_inf (I J : E.Patch) (F : DisplayMap D E) :
    (I ⊓ J).restrict F = I.restrict F ⊓ J.restrict F := rfl

end Patch

/-- An ordinary ideal: local generation is expressed by the image condition `map`. -/
structure Eqn (D : Display k) where
  on (X : D.Test) : Ideal X.base.unop
  map {X Y : D.Test} (f : X ⟶ Y) : (on Y).map (coeff (baseMap f)) = on X

namespace Eqn

@[ext] theorem ext {I J : D.Eqn} (h : ∀ X, I.on X = J.on X) : I = J := by
  cases I; cases J; cases funext h; rfl

theorem on_injective : Function.Injective (on (D := D)) := fun _ _ h => ext (congrFun h)

instance : PartialOrder D.Eqn := PartialOrder.lift on on_injective

theorem le_iff {I J : D.Eqn} : I ≤ J ↔ ∀ X, I.on X ≤ J.on X := .rfl

instance : BoundedOrder D.Eqn where
  top := ⟨fun _ => ⊤, fun _ => Ideal.map_top _⟩
  bot := ⟨fun _ => ⊥, fun _ => Ideal.map_bot⟩
  le_top _ _ := le_top
  bot_le _ _ := bot_le

instance : Max D.Eqn :=
  ⟨fun I J => ⟨fun X => I.on X ⊔ J.on X, fun f => by rw [Ideal.map_sup, I.map f, J.map f]⟩⟩

instance : SemilatticeSup D.Eqn :=
  on_injective.semilatticeSup on .rfl .rfl (fun _ _ => rfl)

instance : One D.Eqn :=
  ⟨⟨fun _ => 1, fun _ => by rw [Ideal.one_eq_top, Ideal.one_eq_top, Ideal.map_top]⟩⟩

instance : Mul D.Eqn :=
  ⟨fun I J => ⟨fun X => I.on X * J.on X, fun f => by rw [Ideal.map_mul, I.map f, J.map f]⟩⟩

instance : Pow D.Eqn ℕ := ⟨fun I n => ⟨fun X => I.on X ^ n, fun f => by
  rw [Ideal.map_pow, I.map f]⟩⟩

instance : CommMonoid D.Eqn :=
  on_injective.commMonoid on rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem pow_on (I : D.Eqn) (n : ℕ) (X : D.Test) :
    (I ^ n).on X = I.on X ^ n := rfl

/-- Restriction. -/
abbrev restrict (I : E.Eqn) (F : DisplayMap D E) : D.Eqn where
  on X := I.on (F.obj X)
  map f := by
    have h := I.map (F.map f)
    rw [F.base_map f] at h
    exact h

@[simp] theorem restrict_on (I : E.Eqn) (F : DisplayMap D E) (X : D.Test) :
    (I.restrict F).on X = I.on (F.obj X) := rfl

theorem restrict_mono {I J : E.Eqn} (h : I ≤ J) (F : DisplayMap D E) :
    I.restrict F ≤ J.restrict F := fun X => h (F.obj X)

@[simp] theorem top_on (X : D.Test) :
    (⊤ : D.Eqn).on X = ⊤ := rfl

theorem restrict_top (F : DisplayMap D E) :
    (⊤ : E.Eqn).restrict F = ⊤ := rfl

@[simp] theorem bot_on (X : D.Test) :
    (⊥ : D.Eqn).on X = ⊥ := rfl

theorem restrict_bot (F : DisplayMap D E) :
    (⊥ : E.Eqn).restrict F = ⊥ := rfl

@[simp] theorem sup_on (I J : D.Eqn) (X : D.Test) :
    (I ⊔ J).on X = I.on X ⊔ J.on X := rfl

theorem restrict_sup (I J : E.Eqn) (F : DisplayMap D E) :
    (I ⊔ J).restrict F = I.restrict F ⊔ J.restrict F := rfl

@[simp] theorem one_on (X : D.Test) :
    (1 : D.Eqn).on X = 1 := rfl

theorem restrict_one (F : DisplayMap D E) :
    (1 : E.Eqn).restrict F = 1 := rfl

@[simp] theorem mul_on (I J : D.Eqn) (X : D.Test) :
    (I * J).on X = I.on X * J.on X := rfl

theorem restrict_mul (I J : E.Eqn) (F : DisplayMap D E) :
    (I * J).restrict F = I.restrict F * J.restrict F := rfl

theorem one_eq_top : (1 : D.Eqn) = ⊤ := ext (fun _ => Ideal.one_eq_top)

instance : IsOrderedMonoid D.Eqn where
  mul_le_mul_left _ _ h _ X := by simp only [mul_on]; exact Ideal.mul_mono (h X) le_rfl

/-- Open of an ideal. -/
abbrev patch (I : D.Eqn) : D.Patch where
  on X := affD (I.on X)
  map f := by rw [preimage_affD, I.map f]

theorem patch_on (I : D.Eqn) (X : D.Test) : I.patch.on X = affD (I.on X) := rfl

theorem patch_mono : Monotone (patch (D := D)) := fun _ _ h X => affD_mono (h X)

@[simp] theorem patch_top : (⊤ : D.Eqn).patch = ⊤ := Patch.ext (fun _ => affD_top)
@[simp] theorem patch_bot : (⊥ : D.Eqn).patch = ⊥ := Patch.ext (fun _ => affD_bot)

theorem patch_sup (I J : D.Eqn) : (I ⊔ J).patch = I.patch ⊔ J.patch :=
  Patch.ext (fun _ => affD_sup _ _)

theorem patch_mul (I J : D.Eqn) : (I * J).patch = I.patch ⊓ J.patch :=
  Patch.ext (fun _ => affD_mul _ _)

@[simp] theorem patch_eq_top_iff (I : D.Eqn) : I.patch = ⊤ ↔ I = ⊤ := by
  refine ⟨fun h => ext (fun X => (affD_eq_top_iff _).mp ?_), ?_⟩
  · rw [← patch_on, h, Patch.top_on]
  · rintro rfl
    exact patch_top

theorem patch_restrict (I : E.Eqn) (F : DisplayMap D E) :
    (I.restrict F).patch = I.patch.restrict F := rfl

end Eqn

end Display

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
