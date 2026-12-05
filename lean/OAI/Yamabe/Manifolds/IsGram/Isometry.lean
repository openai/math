module

public import OAI.Yamabe.Manifolds.Gram.Trace
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace OAI

/-! Positive isometry between metrics. -/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds

open ContinuousLinearMap

private lemma spectral_core {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (c : InnerProductSpace.Core ℝ E) (A : E →ₗ[ℝ] E)
    (ha : ∀ x y, c.inner (A x) y = c.inner x (A y)) :
    ∃ (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (s : _ → ℝ),
      (∀ x, ∑ i, c.inner (e i) x • e i = x) ∧
      (∀ i, A (e i) = s i • e i) ∧
      LinearMap.det A = ∏ i, s i := by
  let := c
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E := .ofCore c.toCore
  have h : A.IsSymmetric := ha
  let b := h.eigenvectorBasis rfl
  exact ⟨b.toBasis, h.eigenvalues rfl, b.sum_repr', h.apply_eigenvectorBasis rfl,
    h.det_eq_prod_eigenvalues rfl⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g h : Gram E} {A B : E →L[ℝ] E}

lemma IsGram.symmetric (hg : IsGram g) (ha : IsGram (g ∘L A)) (x y : E) :
    g (A x) y = g x (A y) :=
  (ha.symm x y).trans (hg.symm (A y) x)

variable [FiniteDimensional ℝ E]
namespace IsGram
variable (hg : IsGram g)
include hg

lemma spectral (ha : IsGram (g ∘L A)) :
    ∃ (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (s : _ → ℝ),
      IsGramFrame g e ∧ (∀ i, A (e i) = s i • e i) ∧
      (∀ i, 0 < s i) ∧ A.det = ∏ i, s i := by
  obtain ⟨e, s, hframe, hs, hd⟩ := spectral_core hg.core A.toLinearMap (hg.symmetric ha)
  change ∀ i, A (e i) = _ at hs
  refine ⟨e, s, ⟨hg, hframe⟩, hs, fun i ↦ ?_, hd⟩
  have hp := ha.pos (e.ne_zero i)
  rw [comp_apply, hs, map_smul, smul_apply, smul_eq_mul] at hp
  exact pos_of_mul_pos_left hp (hg.nonneg _)

lemma det_pos (ha : IsGram (g ∘L A)) : 0 < A.det := by
  obtain ⟨_, _, _, _, hp, hd⟩ := hg.spectral ha
  rw [hd]
  exact Finset.prod_pos fun i _ ↦ hp i

lemma sylvester (ha : IsGram (g ∘L A)) (hb : ∀ x, x ≠ 0 → 0 < g (B x) x)
    {D : E →L[ℝ] E} (hd : B ∘L D + D ∘L A = 0) : D = 0 := by
  obtain ⟨e, s, hf, hs, hp, -⟩ := hg.spectral ha
  refine hf.ext fun i ↦ ?_
  rw [zero_apply]
  by_contra hn
  have he := DFunLike.congr_fun hd (e i)
  rw [add_apply, comp_apply, comp_apply, hs, map_smul, zero_apply] at he
  have h : 0 < g (B (D (e i)) + s i • D (e i)) (D (e i)) := by
    rw [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    exact add_pos (hb _ hn) (mul_pos (hp i) (hg.pos hn))
  rw [he, map_zero, zero_apply] at h
  exact (lt_irrefl _ h).elim

end IsGram

omit [FiniteDimensional ℝ E] in
lemma IsGramFrame.isGram_comp {ι : Type*} [Fintype ι] {b : ι → E}
    (hf : IsGramFrame g b) {s : ι → ℝ}
    (hs : ∀ i, A (b i) = s i • b i) (hp : ∀ i, 0 < s i) : IsGram (g ∘L A) := by
  have he (x y : E) : g (A x) y = ∑ i, s i * (g (b i) x * g (b i) y) := by
    rw [← hf.sum_apply A x, map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hs, map_smul, smul_apply, smul_eq_mul]
    exact mul_left_comm _ _ _
  constructor
  · intro x y
    simp only [comp_apply, he]
    exact Finset.sum_congr rfl fun _ _ ↦ congrArg (_ * ·) (mul_comm _ _)
  · intro x hx
    rw [comp_apply, he]
    obtain ⟨i, hi⟩ : ∃ i, g (b i) x ≠ 0 := by
      refine not_forall.mp fun h ↦ hx ?_
      rw [← hf.sum_repr x]
      simp [h]
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp j).le (mul_self_nonneg _))
      ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_pos (hp i) (mul_self_pos.mpr hi)

namespace IsGram

lemma exists_positive_sqrt (hg : IsGram g) (ha : IsGram (g ∘L A)) :
    ∃ B : E →L[ℝ] E, B ∘L B = A ∧ IsGram (g ∘L B) := by
  obtain ⟨e, s, hf, hs, hp, -⟩ := hg.spectral ha
  let B := (e.constr ℝ (fun i ↦ Real.sqrt (s i) • e i)).toContinuousLinearMap
  have hb (i) : B (e i) = Real.sqrt (s i) • e i := e.constr_basis ℝ _ _
  refine ⟨B, hf.ext fun i ↦ ?_, hf.isGram_comp hb fun i ↦ Real.sqrt_pos.mpr (hp i)⟩
  rw [comp_apply, hb, map_smul, hb, smul_smul, Real.mul_self_sqrt (hp i).le, hs]

omit [FiniteDimensional ℝ E] in
lemma injective_of_comp (ha : IsGram (g ∘L A)) : Function.Injective A :=
  fun _ _ h ↦ ha.injective (congrArg g h)

lemma isInvertible_of_comp (ha : IsGram (g ∘L A)) : A.IsInvertible :=
  Gram.isInvertible_of_injective rfl ha.injective_of_comp

lemma iso_iff_sq (hh : IsGram h) (ha : IsGram (h ∘L A)) :
    IsGramIso g h A ↔ A ∘L A = h.inverse ∘L g := by
  constructor
  · intro hi
    ext x
    exact hh.ext_left fun y ↦ by
      rw [comp_apply, comp_apply, hh.symmetric ha, hi.map, hh.apply_inverse]
  · intro he
    refine ⟨ha.isInvertible_of_comp, fun x y ↦ ?_⟩
    rw [← hh.symmetric ha, ← comp_apply A A, he, comp_apply, hh.apply_inverse]

variable (hg : IsGram g) (hh : IsGram h)
include hg hh

private lemma transport_spec :
    IsGramIso g h (g.transport h) ∧ IsGram (h ∘L g.transport h) := by
  unfold Gram.transport
  apply Classical.epsilon_spec (p := fun A ↦ IsGramIso g h A ∧ IsGram (h ∘L A))
  have ha : IsGram (h ∘L h.inverse ∘L g) := by
    rw [← comp_assoc, hh.isInvertible.self_comp_inverse, id_comp]
    exact hg
  obtain ⟨A, he, hp⟩ := hh.exists_positive_sqrt ha
  exact ⟨A, (hh.iso_iff_sq hp).mpr he, hp⟩

lemma transport : IsGramIso g h (g.transport h) :=
  (transport_spec hg hh).1

lemma positive_transport : IsGram (h ∘L g.transport h) :=
  (transport_spec hg hh).2

lemma transport_sq : g.transport h ∘L g.transport h = h.inverse ∘L g :=
  (hh.iso_iff_sq (hg.positive_transport hh)).mp (hg.transport hh)

lemma det_transport_pos : 0 < (g.transport h).det :=
  hh.det_pos (hg.positive_transport hh)

lemma transport_eq_of_sq (hp : ∀ x, x ≠ 0 → 0 < h (A x) x)
    (he : A ∘L A = h.inverse ∘L g) :
    g.transport h = A := by
  apply sub_eq_zero.mp
  apply hh.sylvester (hg.positive_transport hh) hp
  rw [comp_sub, sub_comp, hg.transport_sq hh, he]
  exact sub_add_sub_cancel _ _ _ |>.trans (sub_self _)

lemma transport_eq (hi : IsGramIso g h A) (hp : IsGram (h ∘L A)) :
    g.transport h = A :=
  hg.transport_eq_of_sq hh (fun _ hx ↦ hp.pos hx) ((hh.iso_iff_sq hp).mp hi)

omit hh in
lemma transport_self : g.transport g = .id ℝ E :=
  hg.transport_eq hg (.refl g) (by simpa using hg)

lemma transport_inverse : (g.transport h).inverse = h.transport g := by
  have hi := hg.transport hh
  refine (hh.transport_eq hg hi.inverse ?_).symm
  have he : g ∘L (g.transport h).inverse = h ∘L g.transport h := by
    ext x y
    rw [comp_apply, comp_apply, ← hi.map_right, hh.symmetric (hg.positive_transport hh)]
  rw [he]
  exact hg.positive_transport hh

end IsGram

lemma IsGramIso.transport_natural [FiniteDimensional ℝ F] {A : E →L[ℝ] F}
    {g' h' : Gram F} (h₁ : IsGramIso g g' A) (h₂ : IsGramIso h h' A)
    (hg : IsGram g) (hh : IsGram h) (x : E) :
    g'.transport h' (A x) = A (g.transport h x) := by
  have hi := h₂.comp ((hg.transport hh).comp h₁.inverse)
  have hp : IsGram (h' ∘L A ∘L g.transport h ∘L A.inverse) := by
    have he : h' ∘L A ∘L g.transport h ∘L A.inverse =
        Gram.pull A.inverse (h ∘L g.transport h) := by
      ext y z
      exact h₂.map_left _ _
    rw [he]
    exact (hg.positive_transport hh).pull h₁.inverse.injective
  rw [(h₁.isGram_iff.mp hg).transport_eq (h₂.isGram_iff.mp hh) hi hp,
    comp_apply, comp_apply, h₁.inverse_apply_self]

lemma IsGram.transport_mix_invertible (hg : IsGram g) (hh : IsGram h) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    ((1 - t) • ContinuousLinearMap.id ℝ E + t • g.transport h).IsInvertible := by
  apply IsGram.isInvertible_of_comp (g := h)
  rw [comp_add, comp_smul, comp_smul, comp_id]
  exact hh.mix (hg.positive_transport hh) ht

end Yamabe.Manifolds

end

end

end OAI
