module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Basic
import OAI.NumberTheory.Transcendence.Groups.Group.Localization

/-!
# Working over a smaller coefficient field

`up` is a ring hom; `down` is a wrong-way choice of preimage when it exists.
This applies also to matrices and units. These operations are coefficientwise
under a success hypothesis, and in particular transfer absolute summability
and evaluation when the coefficients of the initial series are in the subfield.

Related: `OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic`, LaurentSeries.mapHom (we adapt several lemmas here).
-/

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open HahnSeries

variable {J K L X Y : Type*} [Field K] [Field L]

@[expose] public section
noncomputable section

def up (φ : K →+* L) : Puiseux J K →+* Puiseux J L where
  toFun f := f.map φ
  map_zero' := HahnSeries.map_zero φ.toZeroHom
  map_add' _ _ := HahnSeries.map_add φ.toAddMonoidHom
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom

def down (φ : K →+* L) : Puiseux J L → Puiseux J K :=
  Function.invFun (up φ)

def downM (φ : K →+* L) (M : Matrix X Y (Puiseux J L)) : Matrix X Y (Puiseux J K) :=
  M.map (down φ)

/-- Descent success on a matrix: the coefficient choice really gives the matrix back. -/
def OnM (φ : K →+* L) (M : Matrix X Y (Puiseux J L)) : Prop :=
  (downM φ M).map (up φ) = M

variable [Fintype X] [DecidableEq X]

def upU (φ : K →+* L) :
    (Matrix X X (Puiseux J K))ˣ →* (Matrix X X (Puiseux J L))ˣ :=
  Units.map (RingHom.mapMatrix (up φ)).toMonoidHom

def downU (φ : K →+* L) :
    (Matrix X X (Puiseux J L))ˣ → (Matrix X X (Puiseux J K))ˣ :=
  Function.invFun (upU φ)

end
end

public section

variable (φ : K →+* L)

@[simp]
lemma coeff_up (f : Puiseux J K) (i) : (up φ f).coeff i = φ (f.coeff i) := rfl

lemma up_injective : Function.Injective (up (J := J) φ) := by
  intro x y h
  ext
  apply φ.injective
  rw [← coeff_up, ← coeff_up, h]

lemma down_up (x : Puiseux J K) : down φ (up φ x) = x :=
  Function.leftInverse_invFun (up_injective φ) x

lemma up_down {x : Puiseux J L} (h : x ∈ Set.range (up φ)) : up φ (down φ x) = x :=
  Function.invFun_eq h

lemma mem_range_up_iff (x : Puiseux J L) :
    x ∈ Set.range (up φ) ↔ ∀ i, x.coeff i ∈ Set.range φ := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y.coeff i, rfl⟩
  · intro h
    let ψ : ZeroHom L K := {
      toFun := Function.invFun φ
      map_zero' := by simpa using Function.leftInverse_invFun φ.injective 0 }
    refine ⟨x.map ψ, ?_⟩
    ext i
    exact Function.invFun_eq (h i)

lemma support_up (x : Puiseux J K) : (up φ x).support = x.support := by
  ext i
  change (up φ x).coeff i ≠ 0 ↔ x.coeff i ≠ 0
  simp

lemma up_single (i : J → ℤ) (c : K) :
    up φ (single i c) = single i (φ c) :=
  HahnSeries.map_single φ.toZeroHom

lemma up_C (c : K) :
    up (J := J) φ (C c) = C (φ c) :=
  up_single ..

lemma coeffM_map_up (M : Matrix X Y (Puiseux J K)) (i) :
    coeffM (M.map (up φ)) i = (coeffM M i).map φ := rfl

lemma downM_up (M : Matrix X Y (Puiseux J K)) :
    downM φ (M.map (up φ)) = M :=
  Matrix.ext fun _ _ ↦ down_up ..

lemma onM_up (M : Matrix X Y (Puiseux J K)) :
    OnM φ (M.map (up φ)) := by
  rw [OnM, downM_up]

lemma onM_iff (M : Matrix X Y (Puiseux J L)) :
    OnM φ M ↔ ∀ x y, M x y ∈ Set.range (up φ) := by
  constructor
  · intro h x y
    rw [← h]
    exact ⟨_, rfl⟩
  · intro h
    exact Matrix.ext fun x y ↦ up_down _ (h x y)

section

variable [Fintype X] [DecidableEq X]

lemma upU_val (u : (Matrix X X (Puiseux J K))ˣ) :
    (upU φ u).val = u.val.map (up φ) := rfl

lemma upU_injective : Function.Injective (upU (X := X) (J := J) φ) :=
  Units.map_injective (Matrix.map_injective (up_injective _))

lemma downU_up (u : (Matrix X X (Puiseux J K))ˣ) :
    downU φ (upU φ u) = u :=
  Function.leftInverse_invFun (upU_injective φ) u

lemma mem_range_upU (u : (Matrix X X (Puiseux J L))ˣ)
    (h : OnM φ u.val) (h' : OnM φ (u⁻¹).val) :
    u ∈ Set.range (upU φ) := by
  apply Groups.exists_GL_map (up φ) (up_injective φ) u
  rintro ⟨(_ | _), i, j⟩
  · exact (onM_iff ..).mp h i j
  · exact (onM_iff ..).mp h' i j

lemma downU_spec (u : (Matrix X X (Puiseux J L))ˣ)
    (h : OnM φ u.val) (h' : OnM φ (u⁻¹).val) :
    upU φ (downU φ u) = u ∧
    (downU φ u).val = downM φ u.val ∧
    ((downU φ u)⁻¹).val = downM φ (u⁻¹).val := by
  obtain ⟨v, rfl⟩ := mem_range_upU _ _ h h'
  rw [downU_up, ← map_inv, upU_val, upU_val, downM_up, downM_up]
  exact ⟨rfl, rfl, rfl⟩

end

variable [Fintype J] {W : Type*} [NormedField W] (σ : L →+* W) (z : J → W)

lemma absolute_up (x : Puiseux J K) :
    Absolute σ z (up φ x) ↔ Absolute (σ.comp φ) z x := by
  constructor <;> rintro ⟨h, g⟩
  · rw [support_up] at h
    exact ⟨h, g⟩
  · exact ⟨by rw [support_up]; exact h, g⟩

lemma eval_up (x : Puiseux J K) :
    eval σ z (up φ x) = eval (σ.comp φ) z x := rfl

lemma absoluteM_up (M : Matrix X Y (Puiseux J K)) :
    AbsoluteM σ z (M.map (up φ)) ↔ AbsoluteM (σ.comp φ) z M :=
  forall_congr' fun _ => forall_congr' fun _ => absolute_up ..

lemma evalM_up (M : Matrix X Y (Puiseux J K)) :
    evalM σ z (M.map (up φ)) = evalM (σ.comp φ) z M := rfl

variable {φ} {M : Matrix X Y (Puiseux J L)}

lemma OnM.absolute_down (h : OnM φ M) :
    AbsoluteM (σ.comp φ) z (downM φ M) ↔ AbsoluteM σ z M := by
  rw [← absoluteM_up, h]

lemma OnM.eval_down (h : OnM φ M) :
    evalM (σ.comp φ) z (downM φ M) = evalM σ z M := by
  rw [← evalM_up, h]

end

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
