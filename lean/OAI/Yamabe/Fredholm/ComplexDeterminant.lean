module

public import OAI.Yamabe.Fredholm.ColumnAugmentation
public import OAI.Yamabe.Fredholm.ComplexOrientation

/-!
# Naturality of complex determinant orientations

The complex orientations of the kernel and cokernel are compatible with quasi-isomorphisms, direct
sums and complex column augmentations.
-/

namespace OAI

open Function Module ContinuousLinearMap

namespace Yamabe.Fredholm.DetOrientation

noncomputable section

public section

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : E →L[ℝ] F} {J : E →L[ℝ] E} {J' : F →L[ℝ] F}
  {M : A →L[ℝ] B} {K : A →L[ℝ] A} {K' : B →L[ℝ] B}
  {C : V →L[ℝ] F} {I : V →L[ℝ] V}

/-- An operator intertwining two complex structures. -/
structure IsComplex (L : E →L[ℝ] F) (J : E →L[ℝ] E) (J' : F →L[ℝ] F) : Prop where
  sq (x : E) : J (J x) = -x
  sq' (y : F) : J' (J' y) = -y
  comm (x : E) : L (J x) = J' (L x)

theorem bijective_of_sq (h : ∀ x, J (J x) = -x) : Bijective J where
  left _ _ he := neg_injective ((h _).symm.trans ((congrArg J he).trans (h _)))
  right x := ⟨J (-x), (h _).trans (neg_neg x)⟩

namespace IsComplex

theorem ker_sq (h : IsComplex L J J') (x : L.ker) :
    L.kerMap L J (L.kerMap L J x) = -x := by
  apply Subtype.ext
  rw [kerMap_apply h.comm, kerMap_apply h.comm]
  exact h.sq x

theorem cokernel_sq (h : IsComplex L J J') (y : F ⧸ L.range) :
    L.cokMap L J' (L.cokMap L J' y) = -y := by
  obtain ⟨z, rfl⟩ := L.range.mkQ_surjective y
  rw [cokMap_apply h.comm, cokMap_apply h.comm, h.sq', map_neg]

theorem even_finrank_kernel (h : IsComplex L J J') (hl : L.IsFredholm) :
    Even (finrank ℝ L.ker) := by
  have := hl.ker_finiteDimensional
  exact LinearOrientation.even_finrank (J := (L.kerMap L J).toLinearMap) h.ker_sq

theorem even_finrank_cokernel (h : IsComplex L J J') (hl : L.IsFredholm) :
    Even (finrank ℝ (F ⧸ L.range)) := by
  have := hl.cok_finiteDimensional
  exact LinearOrientation.even_finrank (J := (L.cokMap L J').toLinearMap) h.cokernel_sq

theorem even_index (h : IsComplex L J J') (hl : L.IsFredholm) :
    Even L.index :=
  (h.even_finrank_kernel hl).natCast.sub (h.even_finrank_cokernel hl).natCast

theorem isQuasiIso (h : IsComplex L J J') : L.IsQuasiIso L J J' :=
  .of_bijective (bijective_of_sq h.sq) (bijective_of_sq h.sq') h.comm

theorem prodMap (h : IsComplex L J J') (g : IsComplex M K K') :
    IsComplex (L.prodMap M) (J.prodMap K) (J'.prodMap K') where
  sq _ := Prod.ext (h.sq _) (g.sq _)
  sq' _ := Prod.ext (h.sq' _) (g.sq' _)
  comm _ := Prod.ext (h.comm _) (g.comm _)

theorem coprod (h : IsComplex L J J') (sqV : ∀ x, I (I x) = -x)
    (comm : ∀ x, C (I x) = J' (C x)) :
    IsComplex (L.coprod C) (J.prodMap I) J' where
  sq _ := Prod.ext (h.sq _) (sqV _)
  sq' := h.sq'
  comm x := by
    change L (J x.1) + C (I x.2) = J' (L x.1 + C x.2)
    rw [h.comm, comm, map_add]

end IsComplex

theorem surj_complex' (hs : Surjective L) :
    kernelOrientation L (complex L J J') = LinearOrientation.complex (L.kerMap L J).toLinearMap := by
  have := subsingleton_cok hs
  rw [complex, LinearOrientation.complex_eq_pos_of_subsingleton (L.cokMap L J').toLinearMap, kernelOrientation_pair]

/-- On surjective complex operators, complex orientation corresponds to the complex
orientation of the kernel. -/
theorem surj_complex (_h : IsComplex L J J') (hs : Surjective L) :
    kernelOrientation L (complex L J J') = LinearOrientation.complex (L.kerMap L J).toLinearMap :=
  surj_complex' hs

theorem complex_eq_plus (hb : Bijective L) :
    complex L J J' = plus L := by
  have := subsingleton_ker hb.injective
  apply (kernelOrientation L).injective
  rw [surj_complex' hb.surjective, LinearOrientation.complex_eq_pos_of_subsingleton, kernelOrientation_plus]

@[simp]
theorem cast_complex {L' : E →L[ℝ] F} (e : L = L') :
    cast e (complex L J J') = complex L' J J' := by subst L'; rfl

section Map

variable {p : E →L[ℝ] A} {q : F →L[ℝ] B}

/-- Transport through a quasi-isomorphism intertwining complex structures on
kernel and cokernel. -/
theorem map_complex_of_induced (hl : L.IsFredholm)
    (h : IsComplex L J J') (g : IsComplex M K K')
    (u : L.IsQuasiIso M p q)
    (hk : ∀ x, L x = 0 → p (J x) = K (p x))
    (hc : ∀ y, q (J' y) - K' (q y) ∈ M.range) :
    map L M p q (complex L J J') = complex M K K' := by
  have := hl.ker_finiteDimensional
  have := hl.cok_finiteDimensional
  rw [complex, complex, map_pair' u]
  refine congrArg₂ (fun a b => pair M a b) (LinearOrientation.map_complex ?_ _ ?_) (LinearOrientation.map_complex ?_ _ ?_)
  · exact h.ker_sq
  · intro x
    change u.kerEquiv (L.kerMap L J x) = M.kerMap M K (u.kerEquiv x)
    apply Subtype.ext
    rw [kerEquiv_apply, kerMap_apply h.comm, kerMap_apply g.comm, kerEquiv_apply]
    exact hk x x.property
  · exact h.cokernel_sq
  · intro y
    change u.cokEquiv (L.cokMap L J' y) = M.cokMap M K' (u.cokEquiv y)
    obtain ⟨z, rfl⟩ := L.range.mkQ_surjective y
    rw [cokMap_apply h.comm, cokEquiv_mkQ, cokEquiv_mkQ, cokMap_apply g.comm]
    exact (Submodule.Quotient.eq _).mpr (hc z)

/-- Compatibility with complex quasi-isomorphisms. -/
theorem map_complex (hl : L.IsFredholm)
    (h : IsComplex L J J') (g : IsComplex M K K')
    (u : L.IsQuasiIso M p q)
    (hp : ∀ x, p (J x) = K (p x))
    (hq : ∀ y, q (J' y) = K' (q y)) :
    map L M p q (complex L J J') = complex M K K' :=
  map_complex_of_induced hl h g u (fun x _ => hp x)
    (fun y => by rw [hq, sub_self]; exact M.range.zero_mem)

end Map

private theorem map_prod_complex
    {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {f : X →ₗ[ℝ] X} {g : Y →ₗ[ℝ] Y} {k : Z →ₗ[ℝ] Z}
    {e : (X × Y) ≃ₗ[ℝ] Z}
    (hf : ∀ x, f (f x) = -x) (hg : ∀ y, g (g y) = -y)
    (he : ∀ p, k (e p) = e (f p.1, g p.2)) :
    LinearOrientation.map e (LinearOrientation.prod (LinearOrientation.complex f) (LinearOrientation.complex g)) = LinearOrientation.complex k := by
  rw [LinearOrientation.prod_complex hf hg]
  exact LinearOrientation.map_complex (LinearOrientation.prod_sq hf hg) _ fun p => (he p).symm

/-- Compatibility with direct sums. -/
theorem prod_complex (hl : L.IsFredholm) (hm : M.IsFredholm)
    (h : IsComplex L J J') (g : IsComplex M K K') :
    prod L M (complex L J J') (complex M K K') =
      complex (L.prodMap M) (J.prodMap K) (J'.prodMap K') := by
  have := hl.ker_finiteDimensional
  have := hl.cok_finiteDimensional
  have := hm.ker_finiteDimensional
  have := hm.cok_finiteDimensional
  have sign : (-1 : ℤˣ) ^ ((finrank ℝ (F ⧸ L.range) : ℤ) * M.index) = 1 :=
    ((h.even_finrank_cokernel hl).natCast.mul_right M.index).neg_one_zpow
  rw [complex, complex, complex, prod_pair, sign, one_smul]
  refine congrArg₂ (fun a b => pair (L.prodMap M) a b)
    (map_prod_complex ?_ ?_ ?_) (map_prod_complex ?_ ?_ ?_)
  · exact h.ker_sq
  · exact g.ker_sq
  · exact kerMap_prodMap h.comm g.comm
  · exact h.cokernel_sq
  · exact g.cokernel_sq
  · exact cokMap_prodMap h.comm g.comm

namespace CompatibleSplittings

variable
  {X : Type*} [AddCommGroup X] [Module ℝ X]
  {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
  {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
  {f : X ≃ₗ[ℝ] X} {g : Y ≃ₗ[ℝ] Y} {k : Z ≃ₗ[ℝ] Z}
  {s : (X × Y) ≃ₗ[ℝ] Z}

theorem sq_left (h : CompatibleSplittings s s f g k) (hk : ∀ z, k (k z) = -z) (x : X) :
    f (f x) = -x := by
  have eq := hk (s (x, 0))
  rw [h.left, h.left, ← map_neg] at eq
  exact congrArg Prod.fst (s.injective eq)

theorem sq_right (h : CompatibleSplittings s s f g k) (hk : ∀ z, k (k z) = -z) (y : Y) :
    g (g y) = -y := by
  have eq := congrArg (fun z => (s.symm z).2) (hk (s (0, y)))
  simpa only [h.right, map_neg, s.symm_apply_apply, Prod.snd_neg] using eq

/-- Complex orientations multiply in triangular decompositions. -/
theorem complex [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (h : CompatibleSplittings s s f g k) (hk : ∀ z, k (k z) = -z) :
    LinearOrientation.map s (LinearOrientation.prod (LinearOrientation.complex f) (LinearOrientation.complex g)) = LinearOrientation.complex k := by
  let i := s.toLinearMap.comp (LinearMap.inl ℝ X Y)
  let p := (LinearMap.snd ℝ X Y).comp s.symm.toLinearMap
  have ps (x : X × Y) : p (s x) = x.2 := congrArg Prod.snd (s.symm_apply_apply x)
  rw [← LinearOrientation.seq_eq_map (i := i) s (fun _ => rfl) ps]
  apply LinearOrientation.exactSequence_complex
  · intro _ _ he
    exact congrArg Prod.fst (s.injective he)
  · intro z
    constructor
    · obtain ⟨⟨x, y⟩, rfl⟩ := s.surjective z
      rw [ps]
      rintro (rfl : y = 0)
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ps (x, 0)
  · intro y
    exact ⟨_, ps (0, y)⟩
  · exact h.sq_left hk
  · exact hk
  · exact h.sq_right hk
  · exact fun x => (h.left x).symm
  · exact h.right

end CompatibleSplittings

section Aug

variable [FiniteDimensional ℝ V] {T : (E × V) →L[ℝ] E × V}

/-- Pair formula using equivalences induced on homology. -/
theorem complex_pair (h : IsComplex L J J') :
    complex L J J' = pair L (LinearOrientation.complex h.isQuasiIso.kerEquiv) (LinearOrientation.complex h.isQuasiIso.cokEquiv) := by
  rw [complex]; rfl

private theorem augment_complex_of_splitting
    {U D : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup D] [Module ℝ D]
    (hl : L.IsFredholm) (s : ColumnSplitting L C U D)
    (h : IsComplex L J J') (sqV : ∀ x, I (I x) = -x)
    (g : IsComplex (L.coprod C) T J')
    (first : ∀ x, T (x, 0) = (J x, 0))
    (second : ∀ z, (T z).2 = I z.2) :
    augment L C (complex L J J') (LinearOrientation.complex I.toLinearMap) = complex (L.coprod C) T J' := by
  let r := LinearEquiv.ofBijective I.toLinearMap (bijective_of_sq sqV)
  change augment L C _ (LinearOrientation.complex r) = _
  obtain ⟨u, d, hk, hv, hq⟩ := s.compare s h.isQuasiIso g.isQuasiIso r first second
  have := s.fdU
  have := s.fdD
  have := hl.ker_finiteDimensional
  have := (hl.coprod C).cok_finiteDimensional
  have sign : (-1 : ℤˣ) ^ (finrank ℝ (F ⧸ L.range) * finrank ℝ U) = 1 :=
    ((h.even_finrank_cokernel hl).mul_right _).neg_one_pow
  rw [complex_pair h, complex_pair g, ← hv.complex sqV, ← hq.complex h.cokernel_sq,
      augment_pair hl s, hk.complex g.ker_sq, sign, one_smul]

/-- Compatibility with augmentation. The complex structure on the augmented domain
may be upper-triangular. -/
theorem augment_complex_of_extension (hl : L.IsFredholm)
    (h : IsComplex L J J') (sqV : ∀ x, I (I x) = -x)
    (g : IsComplex (L.coprod C) T J')
    (first : ∀ x, T (x, 0) = (J x, 0))
    (second : ∀ z, (T z).2 = I z.2) :
    augment L C (complex L J J') (LinearOrientation.complex I.toLinearMap) = complex (L.coprod C) T J' := by
  obtain ⟨s⟩ := ColumnSplitting.exists_canonical L C
  exact augment_complex_of_splitting hl s h sqV g first second

/-- Compatibility with augmentation by complex columns. -/
theorem augment_complex (hl : L.IsFredholm)
    (h : IsComplex L J J') (sqV : ∀ x, I (I x) = -x)
    (comm : ∀ x, C (I x) = J' (C x)) :
    augment L C (complex L J J') (LinearOrientation.complex I.toLinearMap) =
      complex (L.coprod C) (J.prodMap I) J' :=
  augment_complex_of_extension hl h sqV (h.coprod sqV comm)
    (fun _ => Prod.ext rfl (map_zero I)) fun _ => rfl

end Aug

end
end
end Yamabe.Fredholm.DetOrientation

end OAI
