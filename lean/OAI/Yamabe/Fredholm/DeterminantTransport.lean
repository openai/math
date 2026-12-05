module

public import OAI.Yamabe.Fredholm.OrientationPairs
public import OAI.Analysis.Fredholm.QuasiIsomorphism
public import OAI.Yamabe.Fredholm.OrientationMaps

namespace OAI

/-!
# Transport by quasi-isomorphisms

No Fredholm assumptions needed here. Some properties (`kernelOrientation_map`, `map_plus`) valid even
without assuming a quasi-isomorphism due to the way `LinearOrientation.fmap` is totalized.
-/

open Function
open ContinuousLinearMap

public section

namespace Yamabe.Fredholm.DetOrientation

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {L : E →L[ℝ] F} {L' : E' →L[ℝ] F'}
  {p : E →L[ℝ] E'} {q : F →L[ℝ] F'}

/-- Pair formula using equivalences induced by a quasi-isomorphism.
See also `map_pair`. -/
theorem map_pair' (h : L.IsQuasiIso L' p q) (k : LinearOrientation L.ker)
    (c : LinearOrientation (F ⧸ L.range)) :
    map L L' p q (pair L k c) =
      pair L' (LinearOrientation.map h.kerEquiv k) (LinearOrientation.map h.cokEquiv c) := by
  have hk : Bijective (L.kerMap L' p).toLinearMap := h.ker_bijective
  have hc : Bijective (L.cokMap L' q).toLinearMap := h.cok_bijective
  rw [map_pair, LinearOrientation.fmap_of_bijective hk, LinearOrientation.fmap_of_bijective hc]
  rfl

@[simp]
theorem map_refl (L : E →L[ℝ] F) (o : DetOrientation L) :
    map L L (.id ..) (.id ..) o = o := by
  induction o using induction with
  | pair k c =>
    rw [map_pair, kerMap_id, cokMap_id, coe_id, coe_id, LinearOrientation.fmap_id, LinearOrientation.fmap_id]; rfl

theorem cast_eq_map_id {M : E →L[ℝ] F} (h : L = M) :
    cast h = map L M (.id ..) (.id ..) := by
  subst M
  ext o
  exact (map_refl L o).symm

theorem map_cast {M : E →L[ℝ] F} (h : L = M) (o : DetOrientation L) :
    map M L' p q (cast h o) = map L L' p q o := by cases h; rfl

theorem cast_map {M' : E' →L[ℝ] F'} (h : L' = M') (o : DetOrientation L) :
    cast h (map L L' p q o) = map L M' p q o := by cases h; rfl

@[simp]
theorem cast_plus {M : E →L[ℝ] F} (h : L = M) :
    cast h (plus L) = plus M := by cases h; rfl

/-- Composition. -/
theorem map_comp
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    {L'' : E'' →L[ℝ] F''} {p' : E' →L[ℝ] E''} {q' : F' →L[ℝ] F''}
    (h : L.IsQuasiIso L' p q) (h' : L'.IsQuasiIso L'' p' q') (o : DetOrientation L) :
    map L L'' (p'.comp p) (q'.comp q) o =
      map L' L'' p' q' (map L L' p q o) := by
  induction o using induction with
  | pair k c =>
    rw [map_pair, kerMap_comp h.comm h'.comm, cokMap_comp h.comm h'.comm,
        map_pair, map_pair]
    rw [toLinearMap_comp, toLinearMap_comp, LinearOrientation.fmap_comp_apply, LinearOrientation.fmap_comp_apply]
    · exact h'.cok_bijective
    · exact h.cok_bijective
    · exact h'.ker_bijective
    · exact h.ker_bijective

section Congr

variable {s : E →L[ℝ] E'} {t : F →L[ℝ] F'}

/-- Only the induced maps on kernel and cokernel matter. -/
theorem map_congr
    (hk : L.kerMap L' p = L.kerMap L' s)
    (hc : L.cokMap L' q = L.cokMap L' t) :
    map L L' p q = map L L' s t := by
  ext o
  induction o using induction with
  | pair k c => rw [map_pair, map_pair, hk, hc]

/-- Pointwise version. -/
theorem map_congr'
    (h : ∀ x, L' (p x) = q (L x))
    (h' : ∀ x, L' (s x) = t (L x))
    (hk : ∀ x, L x = 0 → p x = s x)
    (hc : ∀ y, q y - t y ∈ L'.range) :
    map L L' p q = map L L' s t := by
  apply map_congr
  · refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    rw [kerMap_apply h, kerMap_apply h']
    exact hk x x.property
  · apply ContinuousLinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := L.range.mkQ_surjective z
    rw [cokMap_apply h, cokMap_apply h']
    exact (Submodule.Quotient.eq _).mpr (hc y)

/-- Invariance by chain homotopy. -/
theorem map_homotopic (h : L.IsQuasiIso L' p q)
    (r : F → E') (r₀ : r 0 = 0)
    (hs : ∀ x, s x = p x + r (L x))
    (ht : ∀ y, t y = q y + L' (r y)) :
    map L L' s t = map L L' p q := by
  apply map_congr' (h.homotopic r r₀ hs ht).comm h.comm
  · intro x hx
    rw [hs, hx, r₀, add_zero]
  · intro y
    rw [ht, add_sub_cancel_left]
    exact ⟨r y, rfl⟩

end Congr

/-- Inverses. -/
theorem map_symm (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F')
    (h : ∀ x, L' (a x) = b (L x)) :
    map L' L a.symm b.symm = (map L L' a b).symm := by
  have h' (x : E') : L (a.symm x) = b.symm (L' x) := by
    apply b.injective
    rw [b.apply_symm_apply, ← h, a.apply_symm_apply]
  ext o
  rw [SignEquiv.eq_symm_apply, ← map_comp (OAI.Analysis.Fredholm.IsQuasiIso.of_equiv a.symm b.symm h')
      (OAI.Analysis.Fredholm.IsQuasiIso.of_equiv a b h),
    show a.toContinuousLinearMap.comp a.symm.toContinuousLinearMap = .id .. from
      ContinuousLinearMap.ext a.apply_symm_apply,
    show b.toContinuousLinearMap.comp b.symm.toContinuousLinearMap = .id .. from
      ContinuousLinearMap.ext b.apply_symm_apply,
    map_refl]

theorem subsingleton_ker (h : Injective L) : Subsingleton L.ker := by
  rw [show L.ker = ⊥ from LinearMap.ker_eq_bot.mpr h]
  infer_instance

theorem subsingleton_cok (h : Surjective L) : Subsingleton (F ⧸ L.range) := by
  rw [show L.range = ⊤ from LinearMap.range_eq_top.mpr h]
  infer_instance

/-- A quasi-isomorphism respects kernel-orientation identification on surjective operators. -/
theorem kernelOrientation_map (h : Surjective L) (o : DetOrientation L) :
    kernelOrientation L' (map L L' p q o) = LinearOrientation.fmap (L.kerMap L' p).toLinearMap (kernelOrientation L o) := by
  have := subsingleton_cok h
  obtain ⟨k, rfl⟩ := (kernelOrientation L).symm.surjective o
  rw [kernelOrientation_symm, map_pair, LinearOrientation.fmap_pos_of_subsingleton, kernelOrientation_pair, kernelOrientation_pair]

/-- Equivalence version. -/
theorem kernelOrientation_map' (h : L.IsQuasiIso L' p q) (hs : Surjective L) (o : DetOrientation L) :
    kernelOrientation L' (map L L' p q o) = LinearOrientation.map h.kerEquiv (kernelOrientation L o) := by
  have hk : Bijective (L.kerMap L' p).toLinearMap := h.ker_bijective
  rw [kernelOrientation_map hs, LinearOrientation.fmap_of_bijective hk]; rfl

/-- In particular, between invertible operators the positive orientations match. -/
theorem map_plus (h : Bijective L) : map L L' p q (plus L) = plus L' := by
  have := subsingleton_ker h.injective
  apply (kernelOrientation L').injective
  rw [kernelOrientation_map h.surjective, kernelOrientation_plus, kernelOrientation_plus, LinearOrientation.fmap_pos_of_subsingleton]

end Yamabe.Fredholm.DetOrientation

end

end OAI
