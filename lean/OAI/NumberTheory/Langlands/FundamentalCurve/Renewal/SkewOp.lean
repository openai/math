module

public import OAI.NumberTheory.Langlands.QuaternionicBasic

/-!
# A quaternion generator on the ambient Hilbert space

For fc:ht:saturation (Paper 2). Before reaching the final space we use just one piece
of a quaternionic structure: a norm-decreasing, skew anti-linear operator. On vectors
where it preserves norms it automatically squares to minus one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open scoped ComplexConjugate InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

/-- A contractive skew anti-linear operator. -/
structure SkewOp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  J : E →L⋆[ℂ] E
  skew : ∀ x y, ⟪J x, y⟫_ℂ = -⟪J y, x⟫_ℂ
  norm_le : ∀ x, ‖J x‖ ≤ ‖x‖

namespace SkewOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (s : SkewOp E)

/-- Skew complex bilinear form. -/
def omega : E →L[ℂ] E →L[ℂ] ℂ :=
  (innerSL ℂ).comp s.J

lemma omega_apply (x y : E) : s.omega x y = ⟪s.J x, y⟫_ℂ := rfl

/-- The underlying real operator. -/
def op : E →L[ℝ] E where
  toFun := s.J
  map_add' := map_add s.J
  map_smul' c x := by simpa using map_smulₛₗ s.J (c : ℂ) x
  cont := s.J.continuous

@[simp] lemma op_apply (x : E) : s.op x = s.J x := rfl

/-- Real contraction for each of the four units. -/
def L : Q4 → E →L[ℝ] E
  | .one => ContinuousLinearMap.id ℝ E
  | .i => QuatStr.actI.toContinuousLinearEquiv.toContinuousLinearMap
  | .j => s.op
  | .k => QuatStr.actI.toContinuousLinearEquiv.toContinuousLinearMap.comp s.op

@[simp] lemma L_one (x : E) : s.L .one x = x := rfl
@[simp] lemma L_i (x : E) : s.L .i x = Complex.I • x := rfl
@[simp] lemma L_j (x : E) : s.L .j x = s.J x := rfl
@[simp] lemma L_k (x : E) : s.L .k x = Complex.I • s.J x := rfl

lemma L_norm_le (q : Q4) (x : E) : ‖s.L q x‖ ≤ ‖x‖ := by
  cases q <;> simp [norm_smul, s.norm_le]

lemma sq_of_eq (x : E) (h : ‖s.J x‖ = ‖x‖) : s.J (s.J x) = -x := by
  have he : ⟪s.J (s.J x), x⟫_ℝ = -‖x‖^2 := by
    change (⟪s.J (s.J x), x⟫_ℂ).re = _
    rw [s.skew, Complex.neg_re, inner_self_eq_norm_sq_to_K, h]
    simp [sq]
  apply eq_neg_of_add_eq_zero_left
  rw [← norm_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_add_sq_real, he]
  have hle := pow_le_pow_left₀ (norm_nonneg _) (s.norm_le (s.J x)) 2
  rw [h] at hle
  linarith

lemma eq_of_sq (x : E) (h : s.op (s.op x) = -x) : ‖s.op x‖ = ‖x‖ :=
  le_antisymm (s.norm_le x) (by
    have := s.norm_le (s.op x)
    rwa [show s.J (s.op x) = -x from h, norm_neg] at this)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `s` acts as a genuine quaternionic structure on the range. -/
structure Saturated (i : F →ₗᵢ[ℂ] E) : Prop where
  mem : ∀ x, s.op (i x) ∈ Set.range i
  sq : ∀ x, s.op (s.op (i x)) = -(i x)

/-- Quaternionic structure by restriction. -/
theorem exists_quat {i : F →ₗᵢ[ℂ] E} (h : s.Saturated i) :
    ∃ Q : QuatStr F, ∀ x, s.J (i x) = i (Q.J x) := by
  choose J hJ using h.mem
  change ∀ x, i (J x) = s.J (i x) at hJ
  have sq (x) : J (J x) = -x := i.injective (by
    rw [hJ, hJ, map_neg]; exact h.sq x)
  have neg (x) : J (-x) = -J x := i.injective (by rw [hJ, map_neg, map_neg, map_neg, hJ])
  let e : F ≃ₗᵢ⋆[ℂ] F :=
    { toFun := J
      invFun := fun x => -J x
      left_inv := fun x => show -J (J x) = x by rw [sq, neg_neg]
      right_inv := fun x => show J (-J x) = x by rw [neg, sq, neg_neg]
      map_add' := fun x y => i.injective (by rw [hJ, map_add, map_add, map_add, hJ, hJ])
      map_smul' := fun a x => i.injective (by rw [hJ, map_smul, map_smulₛₗ, map_smul, hJ])
      norm_map' := fun x => by
        change ‖J x‖ = _
        rw [← i.norm_map (J x), hJ, ← s.op_apply, s.eq_of_sq _ (h.sq x), i.norm_map] }
  exact ⟨⟨e, sq⟩, fun x => (hJ x).symm⟩

/-- Single saturated direction, compatible with a family of motions. -/
def Good {G : Type*} (i : F →ₗᵢ[ℂ] E) (ρ : G → F →L[ℂ] F) (x : F) : Prop :=
  ‖s.J (i x)‖ = ‖i x‖ ∧
    ∃ y, s.J (i x) = i y ∧ ∀ z, s.J (i (ρ z x)) = i (ρ z y)

/-- Compatibility of a quaternionic structure on a subspace. -/
def Fits (i : F →ₗᵢ[ℂ] E) (Q : QuatStr F) : Prop :=
  ∀ x, s.J (i x) = i (Q.J x)

variable {s} in
theorem Fits.good {G : Type*} {i : F →ₗᵢ[ℂ] E} {ρ : G → F →L[ℂ] F}
    {Q : QuatStr F} (h : s.Fits i Q) (hc : ∀ z x, Q.J (ρ z x) = ρ z (Q.J x)) (x : F) :
    s.Good i ρ x :=
  ⟨by rw [h, i.norm_map, Q.J.norm_map, i.norm_map],
   Q.J x, h x, fun z => by rw [h, hc]⟩

/-- Obtain a commuting quaternionic structure when the good vectors span densely. -/
theorem of_dense {G : Type*} [CompleteSpace F] (i : F →ₗᵢ[ℂ] E) (ρ : G → F →L[ℂ] F)
    (hd : ∀ S : Submodule ℝ F, IsClosed (S : Set F) →
      (∀ x, s.Good i ρ x → x ∈ S) → S = ⊤) :
    ∃ Q : QuatStr F, s.Fits i Q ∧ ∀ z x, Q.J (ρ z x) = ρ z (Q.J x) := by
  have hext (f g : F →L[ℝ] E) (h : ∀ x, s.Good i ρ x → f x = g x) (x : F) :
      f x = g x := by
    have he := hd (f.toLinearMap.eqLocus g.toLinearMap)
      (isClosed_eq f.continuous g.continuous) h
    exact show x ∈ f.toLinearMap.eqLocus g.toLinearMap from he.symm ▸ Submodule.mem_top
  let l := i.toContinuousLinearMap.restrictScalars ℝ
  let t := s.op.comp l
  have hs : s.Saturated i := by
    constructor
    · intro x
      have he := hd (l.toLinearMap.range.comap t.toLinearMap)
        (i.isometry.isClosedEmbedding.isClosed_range.preimage t.continuous)
        (fun x hx => by obtain ⟨y,h,_⟩ := hx.2; exact ⟨y,h.symm⟩)
      change x ∈ l.toLinearMap.range.comap t.toLinearMap
      rw [he]; exact Submodule.mem_top
    · intro x
      exact hext (s.op.comp t) (-l) (fun _ hx => s.sq_of_eq _ hx.1) x
  obtain ⟨Q,hQ⟩ := s.exists_quat hs
  refine ⟨Q,hQ,?_⟩
  intro z x
  apply i.injective
  rw [← hQ]
  refine hext (t.comp ((ρ z).restrictScalars ℝ))
    (l.comp (((ρ z).restrictScalars ℝ).comp
      Q.actJ.toContinuousLinearEquiv.toContinuousLinearMap)) ?_ x
  intro a ha
  obtain ⟨y,h,h'⟩ := ha.2
  rw [hQ] at h
  obtain rfl := i.injective h
  exact h' z

end SkewOp
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
