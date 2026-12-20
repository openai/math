module

public import OAI.RingTheory.LogValuation.AssociatedGraded
public import Mathlib.RingTheory.Localization.Defs

/-!
# Functoriality of the associated graded

For `f` a ring homomorphism and `h : ∀ x, w (f x) ≤ v x` there is
`v.gradedMap w f h : v.AssociatedGraded →+* w.AssociatedGraded`. It sends `v.initialForm d x` (when `v x ≤ d`)
to `w.initialForm d (f x)`. It is graded. It is injective iff equality holds in
`h`.

* `v.gradedAlgHom` is an algebra homomorphism over a trivially valued field.
* `v.gradedAlgebra w h` can be used locally as an instance (requires equality
  of valuations on the base). There is no global instance: for example,
  the self-algebra structure could not definitionally agree.
* `isLocalization_gradedAlgebra` identifies the graded ring after localization
  with the localization at the principal symbols of the denominators.
-/

public noncomputable section

namespace OAI.RingTheory.LogValuation

variable {Γ A B C k : Type*}
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [CommRing A] [CommRing B] [CommRing C] [Field k]
  (v : LogValuation A Γ) (w : LogValuation B Γ)
  {x : A} {d : Γ}

/-! ## Extensionality -/

section
variable {M F : Type*} [AddCommGroup M] [FunLike F v.AssociatedGraded M]
  [AddMonoidHomClass F v.AssociatedGraded M] {a b : F}

theorem graded_ext
    (h : ∀ (d : Γ) x, v x ≤ d → a (v.initialForm d x) = b (v.initialForm d x)) : a = b := by
  apply DFunLike.ext
  intro z
  induction z using v.graded_induction with
  | initialForm d x hx => exact h d x hx
  | add _ _ i j => rw [map_add, map_add, i, j]

theorem graded_ext_principalSymbol (h : ∀ x, a (v.principalSymbol x) = b (v.principalSymbol x)) : a = b := by
  apply DFunLike.ext
  intro z
  induction z using v.principalSymbol_induction with
  | principalSymbol x => exact h x
  | add _ _ i j => rw [map_add, map_add, i, j]

end

/-! ## Functoriality -/

section
variable (f : A →+* B) (h : ∀ x, w (f x) ≤ v x)

/-- Map of associated graded rings induced by a bounded homomorphism. -/
def gradedMap : v.AssociatedGraded →+* w.AssociatedGraded :=
  v.gradedLift (fun d x => w.initialForm d (f x))
    (fun _ _ hx => w.initialForm_eq_zero_of_lt ((h _).trans_lt hx))
    (fun _ _ _ hx hy => by rw [map_add, w.initialForm_add ((h _).trans hx) ((h _).trans hy)])
    (by rw [map_one, w.initialForm_one])
    (fun _ _ _ _ hx hy => by rw [map_mul, w.initialForm_mul ((h _).trans hx) ((h _).trans hy)])

theorem gradedMap_initialForm (hx : v x ≤ d) :
    v.gradedMap w f h (v.initialForm d x) = w.initialForm d (f x) :=
  v.gradedLift_initialForm _ _ _ _ _ hx

theorem gradedMap_respects : v.grading.Respects w.grading (v.gradedMap w f h) := by
  intro d z hz
  obtain ⟨x, hx, rfl⟩ := v.exists_initialForm hz
  rw [gradedMap_initialForm _ _ _ _ hx]
  exact w.hasDegree_initialForm ..

theorem gradedMap_principalSymbol_initialForm (x : A) :
    v.gradedMap w f h (v.principalSymbol x) = w.initialForm (v.value x) (f x) := by
  rw [← v.initialForm_value, gradedMap_initialForm _ _ _ _ (v.le_value x)]

theorem gradedMap_initialForm_of_eq (hx : w (f x) = v x) (d : Γ) :
    v.gradedMap w f h (v.initialForm d x) = w.initialForm d (f x) := by
  by_cases hd : v x = d
  · exact v.gradedMap_initialForm w f h hd.le
  · rw [v.initialForm_eq_zero.mpr hd, map_zero, w.initialForm_eq_zero.mpr (hx.symm ▸ hd)]

theorem gradedMap_principalSymbol (hx : w (f x) = v x) :
    v.gradedMap w f h (v.principalSymbol x) = w.principalSymbol (f x) := by
  rw [v.gradedMap_principalSymbol_initialForm, ← w.initialForm_value]
  have he : v.value x = w.value (f x) := by rw [value, value, hx]
  rw [he]

theorem gradedMap_principalSymbol_of_lt (hx : w (f x) < v x) :
    v.gradedMap w f h (v.principalSymbol x) = 0 := by
  rw [v.gradedMap_principalSymbol_initialForm]
  exact w.initialForm_eq_zero_of_lt (hx.trans_le (v.le_value x))

theorem gradedMap_principalSymbol_eq_if (x : A) :
    v.gradedMap w f h (v.principalSymbol x) = if w (f x) = v x then w.principalSymbol (f x) else 0 := by
  split
  · exact v.gradedMap_principalSymbol w f h ‹_›
  · exact v.gradedMap_principalSymbol_of_lt w f h (lt_of_le_of_ne (h x) ‹_›)

@[simp] theorem gradedMap_id :
    v.gradedMap v (.id A) (fun _ => le_rfl) = .id _ :=
  v.graded_ext_principalSymbol fun _ => v.gradedMap_principalSymbol v _ _ rfl

theorem gradedMap_comp (u : LogValuation C Γ) (g : B →+* C) (i : ∀ y, u (g y) ≤ w y) :
    v.gradedMap u (g.comp f) (fun _ => (i _).trans (h _)) =
      (w.gradedMap u g i).comp (v.gradedMap w f h) := by
  refine v.graded_ext fun d x hx => ?_
  rw [RingHom.comp_apply, v.gradedMap_initialForm _ _ _ hx, v.gradedMap_initialForm _ _ _ hx,
    w.gradedMap_initialForm _ _ _ ((h _).trans hx), RingHom.comp_apply]

theorem gradedMap_injective_iff :
    Function.Injective (v.gradedMap w f h) ↔ ∀ x, w (f x) = v x := by
  constructor
  · intro hi x
    by_contra hx
    have hl := lt_of_le_of_ne (h x) hx
    have hz := (map_eq_zero_iff _ hi).mp (v.gradedMap_principalSymbol_of_lt w f h hl)
    exact (bot_lt_of_lt hl).ne' (v.principalSymbol_eq_zero.mp hz)
  · intro he
    refine (v.gradedMap_respects w f h).injective ?_
    intro z hz
    obtain ⟨x, rfl⟩ := v.exists_principalSymbol hz
    rw [v.gradedMap_principalSymbol w f h (he x), w.principalSymbol_eq_zero, v.principalSymbol_eq_zero, he]
    exact id

theorem gradedMap_injective (he : ∀ x, w (f x) = v x) :
    Function.Injective (v.gradedMap w f (fun _ => (he _).le)) :=
  (v.gradedMap_injective_iff w f _).mpr he

theorem gradedMap_surjective_iff :
    Function.Surjective (v.gradedMap w f h) ↔
      ∀ y, w y ≠ ⊥ → ∃ x, v x ≤ w y ∧ w (y - f x) < w y := by
  constructor
  · intro hs y hy
    rw [w.eq_value_of_ne_bot hy]
    obtain ⟨z, hz, he⟩ := (v.gradedMap_respects w f h).exists_of_surjective hs
      (w.hasDegree_initialForm (w.value y) y)
    obtain ⟨x, hx, rfl⟩ := v.exists_initialForm hz
    rw [v.gradedMap_initialForm w f h hx] at he
    exact ⟨x, hx, (w.initialForm_eq_initialForm (w.le_value y) ((h x).trans hx)).mp he.symm⟩
  · intro ha z
    induction z using w.principalSymbol_induction with
    | principalSymbol y =>
      by_cases hy : w y = ⊥
      · exact ⟨0, by rw [w.principalSymbol_eq_zero.mpr hy, map_zero]⟩
      obtain ⟨x, hx, hl⟩ := ha y hy
      rw [w.eq_value_of_ne_bot hy] at hx hl
      exact ⟨v.initialForm (w.value y) x, by
        rw [v.gradedMap_initialForm w f h hx, ← w.initialForm_value]
        exact ((w.initialForm_eq_initialForm (w.le_value y) ((h x).trans hx)).mpr hl).symm⟩
    | add u z i j =>
      obtain ⟨a, rfl⟩ := i
      obtain ⟨b, rfl⟩ := j
      exact ⟨a + b, map_add ..⟩

theorem gradedMap_surjective_iff_of_eq (he : ∀ x, w (f x) = v x) :
    Function.Surjective (v.gradedMap w f (fun _ => (he _).le)) ↔
      ∀ y, w y ≠ ⊥ → ∃ x, w (y - f x) < w y := by
  rw [gradedMap_surjective_iff]
  constructor
  · intro hs y hy
    obtain ⟨x, _, hx⟩ := hs y hy
    exact ⟨x, hx⟩
  · intro hs y hy
    obtain ⟨x, hx⟩ := hs y hy
    have h' : w (f x) = w y := w.map_eq_of_sub_lt (by rwa [w.map_sub_swap])
    exact ⟨x, ((he x).symm.trans h').le, hx⟩

theorem gradedMap_bijective_of_surjective (he : ∀ x, w (f x) = v x)
    (hs : Function.Surjective f) :
    Function.Bijective (v.gradedMap w f (fun _ => (he _).le)) := by
  refine ⟨v.gradedMap_injective w f he, (v.gradedMap_surjective_iff_of_eq w f he).mpr ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨x, by rw [sub_self, w.map_zero]; exact bot_lt_iff_ne_bot.mpr hy⟩

theorem gradedMap_algebraMap [Algebra k A] [Algebra k B] [v.Trivial k] [w.Trivial k]
    (hf : ∀ c, f (algebraMap k A c) = algebraMap k B c) (c : k) :
    v.gradedMap w f h (algebraMap _ _ c) = algebraMap _ _ c := by
  rw [← v.initialForm_algebraMap, gradedMap_initialForm _ _ _ _ (v.trivial_le c),
    hf, w.initialForm_algebraMap]

end

section
variable [Algebra k A] [Algebra k B] [v.Trivial k] [w.Trivial k]
  (f : A →ₐ[k] B) (h : ∀ x, w (f x) ≤ v x)

/-- Algebra map on associated graded rings. -/
@[expose]
def gradedAlgHom : v.AssociatedGraded →ₐ[k] w.AssociatedGraded where
  __ := v.gradedMap w f.toRingHom h
  commutes' := v.gradedMap_algebraMap w f.toRingHom h f.commutes

@[simp] theorem gradedAlgHom_apply (z : v.AssociatedGraded) :
    v.gradedAlgHom w f h z = v.gradedMap w f.toRingHom h z := rfl

end

/-! ## Local algebra structure -/

section
variable [Algebra A B] (h : ∀ x, w (algebraMap A B x) = v x)

/-- A convenience instance for valued extensions. Use `letI := v.gradedAlgebra w h`. -/
abbrev gradedAlgebra : Algebra v.AssociatedGraded w.AssociatedGraded :=
  (v.gradedMap w (algebraMap A B) (fun _ => (h _).le)).toAlgebra

theorem gradedAlgebra_algebraMap :
    letI := v.gradedAlgebra w h
    algebraMap v.AssociatedGraded w.AssociatedGraded = v.gradedMap w (algebraMap A B) (fun _ => (h _).le) :=
  rfl

theorem gradedAlgebra_algebraMap_principalSymbol (x : A) :
    letI := v.gradedAlgebra w h
    algebraMap v.AssociatedGraded w.AssociatedGraded (v.principalSymbol x) =
      w.principalSymbol (algebraMap A B x) :=
  v.gradedMap_principalSymbol w _ _ (h x)

theorem gradedAlgebra_algebraMap_initialForm (d : Γ) (x : A) :
    letI := v.gradedAlgebra w h
    algebraMap v.AssociatedGraded w.AssociatedGraded (v.initialForm d x) =
      w.initialForm d (algebraMap A B x) :=
  v.gradedMap_initialForm_of_eq w _ _ (h x) d

theorem gradedAlgebra_respects :
    letI := v.gradedAlgebra w h
    v.grading.Respects w.grading (algebraMap v.AssociatedGraded w.AssociatedGraded) :=
  v.gradedMap_respects w _ _

theorem gradedAlgebra_injective :
    letI := v.gradedAlgebra w h
    Function.Injective (algebraMap v.AssociatedGraded w.AssociatedGraded) :=
  v.gradedMap_injective w (algebraMap A B) h

theorem gradedAlgebra_faithfulSMul :
    letI := v.gradedAlgebra w h
    FaithfulSMul v.AssociatedGraded w.AssociatedGraded := by
  let := v.gradedAlgebra w h
  exact (faithfulSMul_iff_algebraMap_injective ..).mpr (v.gradedAlgebra_injective w h)

theorem gradedAlgebra_isScalarTower (k : Type*) [Field k]
    [Algebra k A] [Algebra k B] [IsScalarTower k A B] [v.Trivial k] [w.Trivial k] :
    letI := v.gradedAlgebra w h
    IsScalarTower k v.AssociatedGraded w.AssociatedGraded := by
  let := v.gradedAlgebra w h
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [← w.principalSymbol_algebraMap, ← v.principalSymbol_algebraMap,
    v.gradedAlgebra_algebraMap_principalSymbol w h,
    ← IsScalarTower.algebraMap_apply]

theorem gradedAlgebra_tower (u : LogValuation C Γ)
    [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (i : ∀ y, u (algebraMap B C y) = w y) (j : ∀ x, u (algebraMap A C x) = v x) :
    letI := v.gradedAlgebra w h
    letI := w.gradedAlgebra u i
    letI := v.gradedAlgebra u j
    IsScalarTower v.AssociatedGraded w.AssociatedGraded u.AssociatedGraded := by
  let := v.gradedAlgebra w h
  let := w.gradedAlgebra u i
  let := v.gradedAlgebra u j
  refine IsScalarTower.of_algebraMap_eq' (v.graded_ext_principalSymbol fun x => ?_)
  rw [RingHom.comp_apply, v.gradedAlgebra_algebraMap_principalSymbol u j,
    v.gradedAlgebra_algebraMap_principalSymbol w h,
    w.gradedAlgebra_algebraMap_principalSymbol u i, ← IsScalarTower.algebraMap_apply]

end

/-! ## Localization at principal symbols -/

section

variable {Γ A B : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [CommRing A] [CommRing B] [Algebra A B]
  (v : LogValuation A Γ) (w : LogValuation B Γ)
  (h : ∀ x, w (algebraMap A B x) = v x)
  (S : Submonoid A) [IsLocalization S B]

/-- Localizing the original ring inverts the symbols of the denominators. -/
theorem isLocalization_gradedAlgebra :
    letI := v.gradedAlgebra w h
    IsLocalization (S.map v.principalSymbol) w.AssociatedGraded := by
  let := v.gradedAlgebra w h
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩
    change IsUnit (algebraMap v.AssociatedGraded w.AssociatedGraded (v.principalSymbol x))
    rw [v.gradedAlgebra_algebraMap_principalSymbol w h]
    exact (IsLocalization.map_units B (⟨x, hx⟩ : S)).map w.principalSymbol
  · intro z
    induction z using w.principalSymbol_induction with
    | principalSymbol y =>
      obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj S y
      refine ⟨⟨v.principalSymbol x, ⟨v.principalSymbol s, s, s.property, rfl⟩⟩, ?_⟩
      change w.principalSymbol y * algebraMap v.AssociatedGraded w.AssociatedGraded (v.principalSymbol s) =
        algebraMap v.AssociatedGraded w.AssociatedGraded (v.principalSymbol x)
      rw [v.gradedAlgebra_algebraMap_principalSymbol w h, v.gradedAlgebra_algebraMap_principalSymbol w h,
        ← map_mul]
      exact congrArg w.principalSymbol hx
    | add _ _ i j =>
      obtain ⟨⟨a, s⟩, ha⟩ := i
      obtain ⟨⟨b, t⟩, hb⟩ := j
      refine ⟨⟨a * t + b * s, s * t⟩, ?_⟩
      dsimp only [Submonoid.coe_mul] at *
      rw [map_add, map_mul, map_mul, map_mul, add_mul, ← ha, ← hb,
        mul_assoc, mul_assoc, mul_comm ((algebraMap v.AssociatedGraded w.AssociatedGraded) s)
          ((algebraMap v.AssociatedGraded w.AssociatedGraded) t)]
  · intro x y hxy
    exact ⟨1, by rw [v.gradedAlgebra_injective w h hxy]⟩

end

end OAI.RingTheory.LogValuation
