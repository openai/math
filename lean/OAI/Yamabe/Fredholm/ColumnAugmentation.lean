module

public import OAI.Yamabe.Fredholm.ExactOrientation
public import OAI.Yamabe.Fredholm.DeterminantTransport
public import OAI.Yamabe.Fredholm.AugmentationSequence

namespace OAI

/-!
# Naturality and splitting-independence of finite-column augmentation

Also, augmentation preserves the kernel orientation rule (`kernelOrientation_augment`), and the degenerate
case of adding no columns does nothing (`augment_dim_zero`).
-/

open Function Module ContinuousLinearMap

namespace Yamabe.Fredholm.DetOrientation

noncomputable section

public section

/-! ### Triangular comparisons of split short exact sequences -/

section

variable
  {X : Type*} [AddCommGroup X] [Module ℝ X]
  {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
  {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
  {X' : Type*} [AddCommGroup X'] [Module ℝ X']
  {Y' : Type*} [AddCommGroup Y'] [Module ℝ Y']
  {Z' : Type*} [AddCommGroup Z'] [Module ℝ Z']

/-- The equivalence `h` in charts `s`, `t` is upper-triangular with diagonal `f`, `g`. -/
structure CompatibleSplittings
    (s : (X × Y) ≃ₗ[ℝ] Z) (t : (X' × Y') ≃ₗ[ℝ] Z')
    (f : X ≃ₗ[ℝ] X') (g : Y ≃ₗ[ℝ] Y') (h : Z ≃ₗ[ℝ] Z') : Prop where
  left (x : X) : h (s (x, 0)) = t (f x, 0)
  right (z : Z) : (t.symm (h z)).2 = g (s.symm z).2

private theorem exists_splitTri
    (s : (X × Y) ≃ₗ[ℝ] Z) (t : (X' × Y') ≃ₗ[ℝ] Z')
    (f : X ≃ₗ[ℝ] X') (h : Z ≃ₗ[ℝ] Z')
    (hl : ∀ x, h (s (x, 0)) = t (f x, 0)) :
    ∃ g, CompatibleSplittings s t f g h := by
  let e := (s.trans h).trans t.symm
  have el (x : X) : e (x, 0) = (f x, 0) := (t.symm_apply_eq ..).mpr (hl x)
  let g := LinearMap.snd ℝ _ _ ∘ₗ e.toLinearMap ∘ₗ LinearMap.inr ℝ X Y
  have er (x : X) (y : Y) : (e (x, y)).2 = g y := by
    rw [show (x, y) = (x, 0) + (0, y) from Prod.ext (add_zero _).symm (zero_add _).symm,
      map_add, el]
    exact zero_add _
  have gi : Injective g := (injective_iff_map_eq_zero _).mpr fun y hy => by
    obtain ⟨x, hx⟩ := f.surjective (e (0, y)).1
    have : (0, y) = (x, 0) := e.injective <| by rw [el]; exact Prod.ext hx.symm hy
    exact congrArg Prod.snd this
  have gs : Surjective g := fun y' => by
    obtain ⟨⟨x, y⟩, hxy⟩ := e.surjective (0, y')
    exact ⟨y, (er x y).symm.trans (congrArg Prod.snd hxy)⟩
  refine ⟨.ofBijective g ⟨gi, gs⟩, hl, ?_⟩
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := s.surjective z
  rw [LinearEquiv.symm_apply_apply]
  exact er x y

theorem CompatibleSplittings.map
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {s : (X × Y) ≃ₗ[ℝ] Z} {t : (X' × Y') ≃ₗ[ℝ] Z'}
    {f : X ≃ₗ[ℝ] X'} {g : Y ≃ₗ[ℝ] Y'} {h : Z ≃ₗ[ℝ] Z'}
    (tri : CompatibleSplittings s t f g h) (a : LinearOrientation X) (b : LinearOrientation Y) :
    LinearOrientation.map h (LinearOrientation.map s (LinearOrientation.prod a b)) =
      LinearOrientation.map t (LinearOrientation.prod (LinearOrientation.map f a) (LinearOrientation.map g b)) := by
  apply (LinearOrientation.map t.symm).injective
  rw [LinearOrientation.map_symm_map, ← LinearOrientation.map_trans_apply s, ← LinearOrientation.map_trans_apply]
  apply LinearOrientation.map_prod_upper
  · intro x
    exact (t.symm_apply_eq ..).mpr (tri.left x)
  · intro z
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, tri.right,
      LinearEquiv.symm_apply_apply]

end

/-! ### Triangular comparisons for augmentation -/

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {L : E →L[ℝ] F} {L' : E' →L[ℝ] F'}
  {p : E →L[ℝ] E'} {q : F →L[ℝ] F'}
variable
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {C : V →L[ℝ] F} {C' : V' →L[ℝ] F'}
  {P : (E × V) →L[ℝ] (E' × V')}

variable
  {U : Type*} [AddCommGroup U] [Module ℝ U]
  {D : Type*} [AddCommGroup D] [Module ℝ D]
  {U' : Type*} [AddCommGroup U'] [Module ℝ U']
  {D' : Type*} [AddCommGroup D'] [Module ℝ D']

theorem kerEquiv_apply (h : L.IsQuasiIso L' p q) (x : L.ker) :
    (h.kerEquiv x).val = p x := kerMap_apply h.comm x

theorem cokEquiv_mkQ (h : L.IsQuasiIso L' p q) (y : F) :
    h.cokEquiv (L.range.mkQ y) = L'.range.mkQ (q y) := cokMap_apply h.comm y

theorem cokEquiv_mk (h : L.IsQuasiIso L' p q) (y : F) :
    h.cokEquiv (Submodule.Quotient.mk y) = Submodule.Quotient.mk (q y) :=
  cokMap_mk h.comm y

namespace ColumnSplitting

theorem proj' (s : ColumnSplitting L C U D) (x : (L.coprod C).ker) :
    x.val.2 = s.columnEquiv ((s.kernelEquiv.symm x).2, 0) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := s.kernelEquiv.surjective x
  rw [s.proj, LinearEquiv.symm_apply_apply]

theorem bdry' (s : ColumnSplitting L C U D) (x : V) :
    L.range.mkQ (C x) = s.cokernelEquiv ((s.columnEquiv.symm x).2, 0) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := s.columnEquiv.surjective x
  rw [s.bdry, LinearEquiv.symm_apply_apply]

/-- A quasi-isomorphism extends over augmentation, giving compatible triangular
isomorphisms on the three split short exact sequences. -/
theorem compare
    (s : ColumnSplitting L C U D) (t : ColumnSplitting L' C' U' D')
    (h : L.IsQuasiIso L' p q) (h' : (L.coprod C).IsQuasiIso (L'.coprod C') P q)
    (r : V ≃ₗ[ℝ] V')
    (first : ∀ x, P (x, 0) = (p x, 0))
    (second : ∀ z, (P z).2 = r z.2) :
    ∃ u d,
      CompatibleSplittings s.kernelEquiv t.kernelEquiv h.kerEquiv u h'.kerEquiv ∧
      CompatibleSplittings s.columnEquiv t.columnEquiv u d r ∧
      CompatibleSplittings s.cokernelEquiv t.cokernelEquiv d h'.cokEquiv h.cokEquiv := by
  obtain ⟨u, hk⟩ := exists_splitTri s.kernelEquiv t.kernelEquiv h.kerEquiv h'.kerEquiv fun x =>
    Subtype.ext <| by rw [kerEquiv_apply, s.inc, first, t.inc, kerEquiv_apply]
  obtain ⟨d, hv⟩ := exists_splitTri s.columnEquiv t.columnEquiv u r fun a => by
    have e := t.proj' (h'.kerEquiv (s.kernelEquiv (0, a)))
    rw [hk.right, LinearEquiv.symm_apply_apply, kerEquiv_apply, second, s.proj] at e
    exact e
  refine ⟨u, d, hk, hv, ?_, ?_⟩
  · have comm (v : V) : L'.range.mkQ (q (C v)) = L'.range.mkQ (C' (r v)) := by
      have hx (x : E') : L'.range.mkQ (L' x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      have e : L' (P (0, v)).1 + C' (P (0, v)).2 = q (L 0 + C v) := h'.comm _
      rw [second, map_zero, zero_add] at e
      rw [← e, map_add, hx, zero_add]
    intro a
    rw [← s.bdry 0, cokEquiv_mkQ, comm, t.bdry', hv.right, LinearEquiv.symm_apply_apply]
  · intro c
    obtain ⟨y, rfl⟩ := L.range.mkQ_surjective c
    rw [cokEquiv_mkQ, t.out, s.out, cokEquiv_mkQ]

theorem fdU (s : ColumnSplitting L C U D) [FiniteDimensional ℝ V] : FiniteDimensional ℝ U := by
  have := s.columnEquiv.symm.finiteDimensional
  exact FiniteDimensional.of_surjective (LinearMap.fst ℝ U D) Prod.fst_surjective

theorem fdD (s : ColumnSplitting L C U D) [FiniteDimensional ℝ V] : FiniteDimensional ℝ D := by
  have := s.columnEquiv.symm.finiteDimensional
  exact FiniteDimensional.of_surjective (LinearMap.snd ℝ U D) Prod.snd_surjective

/-- Present orientations for use with `DetOrientation.augment_pair`. -/
theorem exists_repr (s : ColumnSplitting L C U D) (o : DetOrientation L) (v : LinearOrientation V) :
    ∃ k u d c, o = pair L k (LinearOrientation.map s.cokernelEquiv (LinearOrientation.prod d c)) ∧
      v = LinearOrientation.map s.columnEquiv (LinearOrientation.prod u d) := by
  let k := LinearOrientation.pos L.ker
  let d := LinearOrientation.pos D
  obtain ⟨a, rfl⟩ := (pair L k).surjective o
  obtain ⟨a, rfl⟩ := (LinearOrientation.map s.cokernelEquiv).surjective a
  obtain ⟨c, rfl⟩ := (LinearOrientation.prod d).surjective a
  obtain ⟨a, rfl⟩ := (LinearOrientation.map s.columnEquiv).surjective v
  obtain ⟨u, rfl⟩ := (LinearOrientation.prod.flip d).surjective a
  exact ⟨k, u, d, c, rfl, rfl⟩

end ColumnSplitting

/-! ### Naturality -/

section

variable [FiniteDimensional ℝ V]

private theorem natural (hl : L.IsFredholm)
    (s : ColumnSplitting L C U D) (t : ColumnSplitting L' C' U' D')
    (h : L.IsQuasiIso L' p q) (h' : (L.coprod C).IsQuasiIso (L'.coprod C') P q)
    (r : V ≃ₗ[ℝ] V')
    (first : ∀ x, P (x, 0) = (p x, 0))
    (second : ∀ z, (P z).2 = r z.2)
    (o : DetOrientation L) (v : LinearOrientation V) :
    map _ (L'.coprod C') P q (s.augment o v) =
      t.augment (map L L' p q o) (LinearOrientation.map r v) := by
  have := s.fdU
  have := s.fdD
  have := hl.ker_finiteDimensional
  have := (hl.coprod C).cok_finiteDimensional
  obtain ⟨a, b, hk, hv, hq⟩ := s.compare t h h' r first second
  obtain ⟨k, u, d, c, rfl, rfl⟩ := s.exists_repr o v
  rw [s.augment_pair, SignEquiv.map_smul, map_pair' h', map_pair' h, hk.map, hq.map, hv.map,
      t.augment_pair, a.finrank_eq, h.cokEquiv.finrank_eq]

/-- Independence of splitting. -/
theorem augment_eq (hl : L.IsFredholm) (s : ColumnSplitting L C U D) :
    augment L C = s.augment := by
  rw [augment]
  rw [dite_eq_left (ColumnSplitting.exists_canonical L C)]
  let t := (ColumnSplitting.exists_canonical L C).some
  ext o v
  have h := natural hl t s (.refl _) (.refl _) (.refl ..) (fun _ => rfl) (fun _ => rfl) o v
  rw [map_refl, map_refl, LinearOrientation.map_refl] at h
  exact h

/-- Kernel/cokernel presentation. -/
theorem augment_pair (hl : L.IsFredholm) (s : ColumnSplitting L C U D)
    (k : LinearOrientation L.ker) (u : LinearOrientation U) (d : LinearOrientation D) (c : LinearOrientation (F ⧸ (L.coprod C).range)) :
    augment L C (pair L k (LinearOrientation.map s.cokernelEquiv (LinearOrientation.prod d c))) (LinearOrientation.map s.columnEquiv (LinearOrientation.prod u d)) =
      ((-1 : ℤˣ) ^ (finrank ℝ (F ⧸ L.range) * finrank ℝ U)) •
        pair (L.coprod C) (LinearOrientation.map s.kernelEquiv (LinearOrientation.prod k u)) c := by
  rw [augment_eq hl s, s.augment_pair]

variable {r : V →L[ℝ] V'}

/-- Compatibility with quasi-isomorphisms. See `IsQuasiIso.coprodColumn`. -/
theorem map_augment_column (hl : L.IsFredholm) (h : L.IsQuasiIso L' p q)
    (hr : Bijective r)
    (first : ∀ x, P (x, 0) = (p x, 0))
    (second : ∀ z, (P z).2 = r z.2)
    (comm : ∀ z, L'.coprod C' (P z) = q (L.coprod C z))
    (o : DetOrientation L) (v : LinearOrientation V) :
    map (L.coprod C) (L'.coprod C') P q (augment L C o v) =
      augment L' C' (map L L' p q o) (LinearOrientation.fmap r.toLinearMap v) := by
  have h' := h.coprodColumn hr first second comm
  have hr' : Bijective r.toLinearMap := hr
  have := (LinearEquiv.ofBijective r.toLinearMap hr').finiteDimensional
  obtain ⟨s⟩ := ColumnSplitting.exists_canonical L C
  obtain ⟨t⟩ := ColumnSplitting.exists_canonical L' C'
  rw [augment_eq hl s, augment_eq (h.isFredholm_iff.mp hl) t, LinearOrientation.fmap_of_bijective hr']
  exact natural hl s t h h' _ first second o v

/-- Compatibility with quasi-isomorphisms, block-diagonal case. -/
theorem map_augment (hl : L.IsFredholm) (h : L.IsQuasiIso L' p q)
    (hr : Bijective r) (comm : ∀ v, C' (r v) = q (C v))
    (o : DetOrientation L) (v : LinearOrientation V) :
    map (L.coprod C) (L'.coprod C') (p.prodMap r) q (augment L C o v) =
      augment L' C' (map L L' p q o) (LinearOrientation.fmap r.toLinearMap v) :=
  map_augment_column hl h hr
    (fun _ => Prod.ext rfl (map_zero r)) (fun _ => rfl)
    (h.coprod hr comm).comm o v

theorem map_augment_id (hl : L.IsFredholm) (h : L.IsQuasiIso L' p q)
    (C : V →L[ℝ] F) (o : DetOrientation L) (v : LinearOrientation V) :
    map (L.coprod C) (L'.coprod (q.comp C)) (p.prodMap (.id ..)) q (augment L C o v) =
      augment L' (q.comp C) (map L L' p q o) v := by
  rw [map_augment hl h, coe_id, LinearOrientation.fmap_id]
  · rfl
  · exact bijective_id
  · intro; rfl

end

/-! ### Simplifications when columns land in the range -/

section

variable [FiniteDimensional ℝ V]

/-- Pair formula when columns don't change the cokernel. -/
theorem augment_pair_same_cok (hl : L.IsFredholm)
    (e : (L.ker × V) ≃ₗ[ℝ] (L.coprod C).ker)
    (inc : ∀ x, (e (x, 0)).val = (x.val, 0))
    (proj : ∀ x, (e x).val.2 = x.2)
    (f : (F ⧸ L.range) ≃ₗ[ℝ] (F ⧸ (L.coprod C).range))
    (hf : ∀ y, f (L.range.mkQ y) = (L.coprod C).range.mkQ y)
    (k : LinearOrientation L.ker) (c : LinearOrientation (F ⧸ L.range)) (v : LinearOrientation V) :
    augment L C (pair L k c) v =
      ((-1 : ℤˣ) ^ (finrank ℝ (F ⧸ L.range) * finrank ℝ V)) •
        pair (L.coprod C) (LinearOrientation.map e (LinearOrientation.prod k v)) (LinearOrientation.map f c) := by
  have hb (v : V) : L.range.mkQ (C v) = 0 := by
    apply f.injective
    rw [hf, map_zero]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(0, v), ?_⟩
    change L 0 + C v = C v
    rw [map_zero, zero_add]
  let s : ColumnSplitting L C V Unit :=
    { kernelEquiv := e
      columnEquiv := .prodUnique
      cokernelEquiv := LinearEquiv.uniqueProd.trans f.symm
      inc := inc
      proj := fun x u => proj (x, u)
      bdry := fun u _ => (hb u).trans (map_zero f.symm).symm
      out := hf }
  have := (hl.coprod C).cok_finiteDimensional
  have h := augment_pair hl s k v (LinearOrientation.pos _) (LinearOrientation.map f c)
  dsimp only [s] at h
  rw [LinearOrientation.map_prodUnique, LinearOrientation.map_trans_apply, LinearOrientation.map_uniqueProd, LinearOrientation.map_symm_map] at h
  exact h

/-- If `L` is surjective, the enlarged kernel is oriented as kernel then parameter. -/
theorem kernelOrientation_aug' (hl : L.IsFredholm) (hs : Surjective L)
    (e : (L.ker × V) ≃ₗ[ℝ] (L.coprod C).ker)
    (inc : ∀ x, (e (x, 0)).val = (x.val, 0))
    (proj : ∀ x, (e x).val.2 = x.2)
    (o : DetOrientation L) (v : LinearOrientation V) :
    kernelOrientation (L.coprod C) (augment L C o v) = LinearOrientation.map e (LinearOrientation.prod (kernelOrientation L o) v) := by
  have hs' : Surjective (L.coprod C) := by
    rintro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨(x, 0), by simp⟩
  have := subsingleton_cok hs
  have := subsingleton_cok hs'
  obtain ⟨k, rfl⟩ := (kernelOrientation L).symm.surjective o
  rw [kernelOrientation_symm, augment_pair_same_cok hl e inc proj (.ofSubsingleton ..)
      (fun _ => Subsingleton.elim ..),
    finrank_zero_of_subsingleton, zero_mul, uzpow_zero, one_smul, LinearOrientation.map_pos_of_subsingleton,
    kernelOrientation_pair, kernelOrientation_pair]

end

namespace ColumnSplitting

abbrev kernelProjection (L : E →L[ℝ] F) (C : V →L[ℝ] F) : (L.coprod C).ker →ₗ[ℝ] V :=
  (LinearMap.snd ℝ E V).comp (L.coprod C).ker.subtype

theorem exact_kIn_kProj (L : E →L[ℝ] F) (C : V →L[ℝ] F) :
    Function.Exact (kernelInclusion L C) (kernelProjection L C) := by
  intro x
  rw [← exact_kIn_kQuo L C x]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem kProj_surjective (hs : Surjective L) (C : V →L[ℝ] F) :
    Surjective (kernelProjection L C) := by
  intro v
  obtain ⟨x, hx⟩ := hs (-C v)
  refine ⟨⟨(x, v), ?_⟩, rfl⟩
  change L x + C v = 0
  rw [hx, neg_add_cancel]

end ColumnSplitting

/-- If `L` is surjective, the enlarged kernel is oriented as kernel then parameter.
See also `kernelOrientation_aug'` which computes this via a given splitting. -/
theorem kernelOrientation_augment [FiniteDimensional ℝ V] (hl : L.IsFredholm) (hs : Surjective L)
    (C : V →L[ℝ] F) (o : DetOrientation L) (v : LinearOrientation V) :
    kernelOrientation (L.coprod C) (augment L C o v) =
      LinearOrientation.exactSequence (ColumnSplitting.kernelInclusion L C) (ColumnSplitting.kernelProjection L C) (kernelOrientation L o) v := by
  obtain ⟨e, he, he'⟩ := LinearOrientation.exists_split (ColumnSplitting.kIn_injective L C)
    (ColumnSplitting.exact_kIn_kProj L C) (ColumnSplitting.kProj_surjective hs C)
  rw [LinearOrientation.seq_eq_map e he he']
  exact kernelOrientation_aug' hl hs e (fun x => by rw [he]; rfl) he' o v

/-- Adding no columns does nothing. -/
theorem augment_dim_zero [Subsingleton V] (hl : L.IsFredholm) (C : V →L[ℝ] F) (o : DetOrientation L) :
    augment L C o (LinearOrientation.pos _) = map L (L.coprod C) (.inl ..) (.id ..) o := by
  let : Unique V := ⟨⟨0⟩, fun _ => Subsingleton.elim ..⟩
  have h : L.IsQuasiIso (L.coprod C) (.inl ..) (.id ..) := by
    apply OAI.Analysis.Fredholm.IsQuasiIso.of_bijective _ bijective_id
    · intro x
      simp
    · exact (LinearEquiv.prodUnique (R := ℝ) (M := E) (M₂ := V)).symm.bijective
  have := hl.ker_finiteDimensional
  induction o using induction with
  | pair k c =>
    rw [augment_pair_same_cok hl (LinearEquiv.prodUnique.trans h.kerEquiv)
        (fun x => kerEquiv_apply h x) (fun _ => Subsingleton.elim ..)
        h.cokEquiv (fun y => cokEquiv_mkQ h y),
      LinearOrientation.map_trans_apply, LinearOrientation.map_prodUnique,
      finrank_zero_of_subsingleton (M := V), mul_zero, uzpow_zero, one_smul, map_pair' h]

end
end
end Yamabe.Fredholm.DetOrientation

end OAI
