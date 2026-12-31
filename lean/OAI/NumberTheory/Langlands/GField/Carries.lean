module

public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Fields carrying a function on the absolute Galois group

`K.Carries f` means f factors through K.G. Includes lifting and the
minimal field (`GField.level`) for a hom with open kernel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GField

variable {K L : GField} {M : Type*}

section Set

/-- f factors through K.G. -/
def Carries (K : GField) (f : AbsGal ℚ → M) : Prop :=
  ∀ x y, K.proj x = K.proj y → f x = f y

/-- Lift along the quotient K.proj. Has the expected property under `Carries`. -/
def lift (K : GField) (f : AbsGal ℚ → M) (g : K.G) : M :=
  f (K.surjective_proj g).choose

variable {f : AbsGal ℚ → M}

lemma Carries.lift_proj (h : K.Carries f) (x : AbsGal ℚ) :
    K.lift f (K.proj x) = f x :=
  h _ _ (K.surjective_proj _).choose_spec

lemma Carries.mono (h : K.Carries f) (e : K ≤ L) : L.Carries f := by
  intro x y hxy
  exact h _ _ (by rw [← res_proj e, ← res_proj e, hxy])

lemma Carries.lift_res (h : K.Carries f) (e : K ≤ L) (g : L.G) :
    K.lift f (res e g) = L.lift f g := by
  obtain ⟨x, rfl⟩ := L.surjective_proj g
  rw [res_proj, h.lift_proj, (h.mono e).lift_proj]

lemma carries_comp_proj (F : K.G → M) : K.Carries (F ∘ K.proj) :=
  fun _ _ => congrArg F

lemma Carries.comp {N : Type*} (h : K.Carries f) (F : M → N) : K.Carries (F ∘ f) :=
  fun _ _ e => congrArg F (h _ _ e)

end Set

variable [Monoid M] {f : AbsGal ℚ →* M}

/-- Lift as a monoid homomorphism. -/
def Carries.liftHom (h : K.Carries f) : K.G →* M where
  toFun := K.lift f
  map_one' := by rw [← map_one K.proj, h.lift_proj, map_one]
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := K.surjective_proj a
    obtain ⟨y, rfl⟩ := K.surjective_proj b
    rw [← map_mul, h.lift_proj, h.lift_proj, h.lift_proj, map_mul]

lemma Carries.liftHom_apply (h : K.Carries f) (a : K.G) :
    h.liftHom a = K.lift f a := rfl

lemma Carries.liftHom_proj (h : K.Carries f) (x : AbsGal ℚ) :
    h.liftHom (K.proj x) = f x :=
  h.lift_proj x

lemma carries_iff : K.Carries f ↔ K.U.toSubgroup ≤ f.ker := by
  constructor
  · intro h x hx
    rw [MonoidHom.mem_ker, ← map_one f]
    exact h x 1 (by rw [map_one]; exact K.proj_eq_one.mpr hx)
  · intro h x y hxy
    have he : y⁻¹ * x ∈ f.ker := h (K.proj_eq_one.mp (by simp [hxy]))
    rw [← mul_inv_cancel_left y x, map_mul, MonoidHom.mem_ker.mp he, mul_one]

open Classical in
/-- Minimal field carrying f, if the kernel is open. -/
def level (f : AbsGal ℚ →* M) : GField :=
  if ho : IsOpen (f.ker : Set (AbsGal ℚ)) then GField.fixed ⟨f.ker, ho⟩ f.normal_ker else ⊥

lemma U_level (ho : IsOpen (f.ker : Set (AbsGal ℚ))) :
    (level f).U.toSubgroup = f.ker := by
  rw [level, dite_eq_left ho, U_fixed]

lemma level_le_iff (ho : IsOpen (f.ker : Set (AbsGal ℚ))) (K : GField) :
    level f ≤ K ↔ K.Carries f := by
  rw [← toLField_le, ← LField.U_le, carries_iff]
  exact iff_of_eq (congrArg (K.U.toSubgroup ≤ ·) (U_level ho))

lemma carries_level (ho : IsOpen (f.ker : Set (AbsGal ℚ))) : (level f).Carries f :=
  (level_le_iff ho _).mp le_rfl

lemma injective_lift_level (ho : IsOpen (f.ker : Set (AbsGal ℚ))) :
    Function.Injective ((level f).lift f) := by
  intro a b h
  obtain ⟨x, rfl⟩ := (level f).surjective_proj a
  obtain ⟨y, rfl⟩ := (level f).surjective_proj b
  rw [(carries_level ho).lift_proj, (carries_level ho).lift_proj] at h
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, proj_eq_one]
  change _ ∈ (level f).U.toSubgroup
  rw [U_level ho, MonoidHom.mem_ker, map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]

lemma d_level_le [Finite M] (ho : IsOpen (f.ker : Set (AbsGal ℚ))) :
    (level f).d ≤ Nat.card M := by
  rw [← card_G]
  exact Nat.card_le_card_of_injective _ (injective_lift_level ho)

end OAI.NumberTheory.Langlands.GField
