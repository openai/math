module

public import Mathlib.Basic.Real.Sign
public import OAI.Yamabe.Fredholm.ManifoldOrientation
public import OAI.Yamabe.Fredholm.ProductOrientation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OAI

/-!
# Signs for maps of oriented vector spaces
-/

public section

open Function Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Fredholm.LinearOrientation

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {o : LinearOrientation E} {p : LinearOrientation F} {q : LinearOrientation G} {r : LinearOrientation H}
  {A : E →L[ℝ] F} {B : F →L[ℝ] G} {n : ℕ}

theorem det_ne_zero_iff_bijective [FiniteDimensional ℝ E] {A : E →L[ℝ] E} :
    A.det ≠ 0 ↔ Bijective A := by
  change ¬LinearMap.det A.toLinearMap = 0 ↔ Bijective A.toLinearMap
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot,
    Bijective, ← LinearMap.injective_iff_surjective, and_self]

theorem cmap_coe (e : E ≃L[ℝ] F) :
    cmap (e : E →L[ℝ] F) = map e.toLinearEquiv :=
  fmap_toLinearMap _

@[simp]
theorem cmap_id : cmap (ContinuousLinearMap.id ℝ E) = .refl _ :=
  fmap_id

theorem cmap_comp (hB : Bijective B) (hA : Bijective A) :
    cmap (B ∘L A) = (cmap A).trans (cmap B) :=
  fmap_comp (f := B.toLinearMap) (g := A.toLinearMap) hB hA

theorem cmap_comp_apply (hB : Bijective B) (hA : Bijective A) (o : LinearOrientation E) :
    cmap (B ∘L A) o = cmap B (cmap A o) := by
  rw [cmap_comp hB hA]; rfl

theorem Pos.bijective (h : Pos o p A) : Bijective A := h.1

theorem Pos.cmap_eq (h : Pos o p A) : cmap A o = p := h.2

theorem pos_id (o : LinearOrientation E) : Pos o o (ContinuousLinearMap.id ℝ E) :=
  ⟨bijective_id, by rw [cmap_id]; rfl⟩

theorem pos_cmap (o : LinearOrientation E) (h : Bijective A) : Pos o (cmap A o) A := ⟨h, rfl⟩

theorem pos_cmap_symm (p : LinearOrientation F) (h : Bijective A) :
    Pos ((cmap A).symm p) p A :=
  ⟨h, SignEquiv.apply_symm_apply ..⟩

theorem Pos.comp (hB : Pos p q B) (hA : Pos o p A) : Pos o q (B ∘L A) :=
  ⟨hB.1.comp hA.1, by rw [cmap_comp_apply hB.1 hA.1, hA.2, hB.2]⟩

theorem Pos.of_comp_left (h : Pos o q (B ∘L A)) (hB : Pos p q B) :
    Pos o p A := by
  have hA : Bijective A := (hB.1.of_comp_iff' A).1 h.1
  exact ⟨hA, (cmap B).injective (by rw [← cmap_comp_apply hB.1 hA, h.2, hB.2])⟩

theorem Pos.of_comp_right (h : Pos o q (B ∘L A)) (hA : Pos o p A) :
    Pos p q B := by
  have hB : Bijective B := (hA.1.of_comp_iff B).1 h.1
  exact ⟨hB, by rw [← hA.2, ← cmap_comp_apply hB hA.1, h.2]⟩

theorem Pos.smul (h : Pos o p A) (s : ℤˣ) :
    Pos (s • o) (s • p) A :=
  ⟨h.1, by rw [SignEquiv.map_smul, h.2]⟩

theorem Pos.symm {e : E ≃L[ℝ] F} (h : Pos o p (e : E →L[ℝ] F)) :
    Pos p o (e.symm : F →L[ℝ] E) := by
  apply Pos.of_comp_left _ h
  simpa using pos_id p

theorem Pos.isInvertible [FiniteDimensional ℝ E] (h : Pos o p A) :
    A.IsInvertible :=
  ⟨(LinearEquiv.ofBijective A.toLinearMap h.1).toContinuousLinearEquiv, by ext; rfl⟩

theorem Pos.prodMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (hA : Pos o p A) {B : G →L[ℝ] H} (hB : Pos q r B) :
    Pos (prod o q) (prod p r) (A.prodMap B) := by
  refine ⟨hA.1.prodMap hB.1, ?_⟩
  rw [← hA.2, ← hB.2]
  exact fmap_prodMap (f := A.toLinearMap) (g := B.toLinearMap) hA.1 hB.1 o q

theorem pos_iff_det_pos [FiniteDimensional ℝ E] {A : E →L[ℝ] E} :
    Pos o o A ↔ 0 < A.det := by
  constructor
  · exact fun h => (fmap_eq_iff (f := A.toLinearMap) h.1 o).mp h.2
  · intro h
    have hb := det_ne_zero_iff_bijective.mp h.ne'
    exact ⟨hb, (fmap_eq_iff (f := A.toLinearMap) hb o).mpr h⟩

/-- Positivity is stable. -/
theorem Pos.eventually [FiniteDimensional ℝ E] (h : Pos o p A) :
    ∀ᶠ A' in 𝓝 A, Pos o p A' := by
  obtain ⟨e, rfl⟩ := h.isInvertible
  let B : F →L[ℝ] E := e.symm
  have hB : Pos p o B := h.symm
  have hc : Continuous (fun A' : E →L[ℝ] F => (B ∘L A').det) :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp continuous_id)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
    (pos_iff_det_pos.mp (hB.comp h)))] with A' hA'
  exact (pos_iff_det_pos.mpr hA').of_comp_left hB

theorem eventually_cmap_eq [FiniteDimensional ℝ E] (h : Bijective A) :
    ∀ᶠ A' in 𝓝 A, cmap A' = cmap A := by
  filter_upwards [(pos_cmap (pos E) h).eventually] with A' hA'
  exact SignEquiv.ext_at _ hA'.2

/-! ### Signs of frames -/

variable {e : (Fin n → ℝ) →L[ℝ] E}

theorem sgn_of_bijective (o : LinearOrientation E) (he : Bijective e) :
    o.sgn e = ((cmap e (standard n) /ₛ o : ℤˣ) : ℤ) :=
  ite_eq_left he

theorem sgn_of_not_bijective (o : LinearOrientation E) (he : ¬ Bijective e) : o.sgn e = 0 :=
  ite_eq_right he

theorem sgn_eq_or (o : LinearOrientation E) (he : Bijective e) :
    o.sgn e = 1 ∨ o.sgn e = -1 := by
  rw [sgn_of_bijective _ he]
  rcases Int.units_eq_one_or (cmap e (standard n) /ₛ o) with h | h <;> simp [h]

theorem abs_sgn (o : LinearOrientation E) (he : Bijective e) : |o.sgn e| = 1 := by
  rcases sgn_eq_or o he with h | h <;> simp [h]

theorem sgn_mul_self (o : LinearOrientation E) (he : Bijective e) : o.sgn e * o.sgn e = 1 := by
  rcases sgn_eq_or o he with h | h <;> simp [h]

theorem sgn_eq_one_iff : o.sgn e = 1 ↔ Pos (standard n) o e := by
  by_cases he : Bijective e
  · rw [sgn_of_bijective _ he, Pos, and_iff_right he, ← sdiv_eq_one_iff_eq (p₁ := cmap e _)]
    norm_cast
    exact ⟨fun h => Units.ext h, fun h => by rw [h]; rfl⟩
  · simp [sgn_of_not_bijective o he, Pos, he]

theorem sgn_smul (s : ℤˣ) (o : LinearOrientation E) (e : (Fin n → ℝ) →L[ℝ] E) :
    (s • o).sgn e = (s : ℤ) * o.sgn e := by
  by_cases he : Bijective e
  · simp [sgn_of_bijective _ he, sdiv_smul_right]
  · simp [sgn_of_not_bijective _ he]

theorem sgn_injective (he : Bijective e) {o' : LinearOrientation E} :
    o.sgn e = o'.sgn e ↔ o = o' := by
  rw [sgn_of_bijective _ he, sgn_of_bijective _ he]
  rw [sdiv_comm _ o, sdiv_comm _ o']
  constructor
  · intro h
    have h' : o /ₛ cmap e (standard n) = o' /ₛ cmap e (standard n) := Units.ext (Int.cast_injective h)
    simpa using congrArg (· • cmap e (standard n)) h'
  · intro h; rw [h]

theorem Pos.sgn_comp (h : Pos o p A) (e : (Fin n → ℝ) →L[ℝ] E) :
    p.sgn (A ∘L e) = o.sgn e := by
  have hiff : Bijective (A ∘L e) ↔ Bijective e := h.1.of_comp_iff' e
  by_cases he : Bijective e
  · rw [sgn_of_bijective _ he, sgn_of_bijective _ (hiff.mpr he),
      cmap_comp_apply h.1 he, ← h.2, SignEquiv.sdiv_apply]
  · rw [sgn_of_not_bijective _ he, sgn_of_not_bijective _ (mt hiff.mp he)]

theorem sign_cast_of_ne {x : ℝ} (hx : x ≠ 0) : ((sign x : ℤ) : ℝ) = Real.sign x := by
  rcases hx.lt_or_gt with h | h
  · simp [sign_of_neg h, Real.sign_of_neg h]
  · simp [sign_of_pos h, Real.sign_of_pos h]

theorem sgn_comp (o : LinearOrientation E) (e : (Fin n → ℝ) →L[ℝ] E)
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    o.sgn (e ∘L A) = Real.sign A.det * o.sgn e := by
  by_cases hA : Bijective A
  · have hiff : Bijective (e ∘L A) ↔ Bijective e := hA.of_comp_iff e
    by_cases he : Bijective e
    · have : cmap A (standard n) = sign A.det • standard n :=
        fmap_eq_sign_smul (f := A.toLinearMap) hA _
      rw [sgn_of_bijective _ he, sgn_of_bijective _ (hiff.mpr he),
        cmap_comp_apply he hA, this, SignEquiv.map_smul, smul_sdiv_assoc,
        Units.val_mul, Int.cast_mul, sign_cast_of_ne (det_ne_zero_iff_bijective.mpr hA)]
    · rw [sgn_of_not_bijective _ he, sgn_of_not_bijective _ (mt hiff.mp he), mul_zero]
  · have h : ¬ Bijective (e ∘L A) := by
      intro h
      have hi : Injective A := fun _ _ hx => h.1 (congrArg e hx)
      exact hA ⟨hi, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi⟩
    rw [sgn_of_not_bijective _ h, not_ne_iff.mp (mt det_ne_zero_iff_bijective.mp hA),
      Real.sign_zero, zero_mul]

theorem sgn_comp_mul_det (o : LinearOrientation E) (e : (Fin n → ℝ) →L[ℝ] E)
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    o.sgn (e ∘L A) * A.det = |A.det| * o.sgn e := by
  rw [sgn_comp, mul_right_comm]
  rcases lt_trichotomy A.det 0 with h | h | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h, abs_of_pos h]

theorem sgn_comp_mul_abs_det (o : LinearOrientation E) (e : (Fin n → ℝ) →L[ℝ] E)
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    o.sgn (e ∘L A) * |A.det| = A.det * o.sgn e := by
  rw [sgn_comp, mul_right_comm]
  rcases lt_trichotomy A.det 0 with h | h | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h, abs_of_pos h]

end Yamabe.Fredholm.LinearOrientation

end

end OAI
