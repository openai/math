module

public import OAI.Yamabe.Fredholm.ColumnAugmentation

namespace OAI

/-!
# Associativity of finite-column augmentation

Construct a single `ColumnSplitting` from two successive such splittings.
On kernels and cokernels we use the two splittings directly. On parameter spaces,
their sum must be corrected by a shear. This is the correction enforcing:

* that a kernel vector in the twice-augmented problem projects to the right
  first-parameter component;
* and that a cokernel class hit by a second column lifts precisely to the class
  specified in the original cokernel, not just modulo classes hit by first columns.

This construction gives `augment_assoc` after accounting for the sign when permuting parameters.
We deduce `augment_swap`, interchanging two batches of columns.
-/

open Module ContinuousLinearMap

namespace Yamabe.Fredholm

noncomputable section

namespace LinearOrientation

variable
  {A : Type*} [AddCommGroup A] [Module ℝ A]
  {B : Type*} [AddCommGroup B] [Module ℝ B]
  {C : Type*} [AddCommGroup C] [Module ℝ C]
  {D : Type*} [AddCommGroup D] [Module ℝ D]

open LinearEquiv in
public theorem map_prodProdProdComm
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ C] [FiniteDimensional ℝ D]
    (a : LinearOrientation A) (b : LinearOrientation B) (c : LinearOrientation C) (d : LinearOrientation D) :
    map (.prodProdProdComm ℝ A B C D) (prod (prod a b) (prod c d)) =
      ((-1 : ℤˣ) ^ (finrank ℝ B * finrank ℝ C)) • prod (prod a c) (prod b d) := by
  have e : prodProdProdComm ℝ A B C D =
      prodAssoc .. ≪≫ₗ
      LinearEquiv.prodCongr (.refl ..) ((prodAssoc ..).symm ≪≫ₗ
        LinearEquiv.prodCongr (prodComm ℝ B C) (.refl ..) ≪≫ₗ prodAssoc ..) ≪≫ₗ
      (prodAssoc ..).symm :=
    LinearEquiv.ext fun _ => rfl
  rw [e]
  simp only [map_trans_apply, map_prodCongr, map_prodAssoc, map_prodAssoc_symm,
    map_prodComm, map_refl, SignEquiv.refl_apply, SignEquiv.map_smul, SignEquiv.smul_apply]

end LinearOrientation

namespace DetOrientation

/-! ### Splittings -/

section

variable
  {X : Type*} [AddCommGroup X] [Module ℝ X]
  {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
  {A : Type*} [AddCommGroup A] [Module ℝ A]
  {B : Type*} [AddCommGroup B] [Module ℝ B]

/-- Upper triangular block isomorphism, specifying the upper right entry directly. -/
private def up (e : X ≃ₗ[ℝ] A) (f : Y ≃ₗ[ℝ] B) (g : Y →ₗ[ℝ] A) :
    (X × Y) ≃ₗ[ℝ] (A × B) where
  __ := (e.toLinearMap.coprod g).prod (f.toLinearMap.comp (.snd ..))
  invFun z := (e.symm (z.1 - g (f.symm z.2)), f.symm z.2)
  left_inv := by
    rintro ⟨x, y⟩
    change (e.symm (e x + g y - g (f.symm (f y))), f.symm (f y)) = _
    simp
  right_inv := by
    rintro ⟨a, b⟩
    change (e (e.symm (a - g (f.symm b))) + g (f.symm b), f (f.symm b)) = _
    simp

private theorem map_up [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (e : X ≃ₗ[ℝ] A) (f : Y ≃ₗ[ℝ] B) (g : Y →ₗ[ℝ] A) (x : LinearOrientation X) (y : LinearOrientation Y) :
    LinearOrientation.map (up e f g) (LinearOrientation.prod x y) = LinearOrientation.prod (LinearOrientation.map e x) (LinearOrientation.map f y) := by
  apply LinearOrientation.map_prod_upper
  · intro x
    change (e x + g 0, f 0) = _
    rw [map_zero, add_zero, map_zero]
  · intro; rfl

end

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : E →L[ℝ] F} {C : V →L[ℝ] F} {C' : W →L[ℝ] F}

public theorem quasi_assoc (L : E →L[ℝ] F) (C : V →L[ℝ] F) (C' : W →L[ℝ] F) :
    ((L.coprod C).coprod C').IsQuasiIso (L.coprod (C.coprod C'))
      (ContinuousLinearEquiv.prodAssoc ℝ E V W) (.id ..) :=
  IsQuasiIso.of_bijective (ContinuousLinearEquiv.prodAssoc ℝ E V W).bijective Function.bijective_id
    (fun _ => (add_assoc _ _ _).symm)

variable
  {U : Type*} [AddCommGroup U] [Module ℝ U]
  {D : Type*} [AddCommGroup D] [Module ℝ D]
  {U' : Type*} [AddCommGroup U'] [Module ℝ U']
  {D' : Type*} [AddCommGroup D'] [Module ℝ D']
  (s : ColumnSplitting L C U D) (t : ColumnSplitting (L.coprod C) C' U' D')

local notation "L₂" => ContinuousLinearMap.coprod (L.coprod C) C'
local notation "Lₐ" => L.coprod (C.coprod C')
local notation "H" => quasi_assoc L C C'

namespace ColumnSplitting

private def totalKernel : (L.ker × U × U') ≃ₗ[ℝ] (Lₐ).ker :=
  (LinearEquiv.prodAssoc ..).symm ≪≫ₗ s.kernelEquiv.prodCongr (.refl ..) ≪≫ₗ t.kernelEquiv ≪≫ₗ (H).kerEquiv

private def totalCokernel : ((D × D') × (F ⧸ (Lₐ).range)) ≃ₗ[ℝ] (F ⧸ L.range) :=
  LinearEquiv.prodCongr (.refl ..) (H).cokEquiv.symm ≪≫ₗ LinearEquiv.prodAssoc .. ≪≫ₗ
    LinearEquiv.prodCongr (.refl ..) t.cokernelEquiv ≪≫ₗ s.cokernelEquiv

private def shiftU : U' →ₗ[ℝ] V :=
  LinearMap.snd ℝ E V ∘ₗ LinearMap.fst .. ∘ₗ (L₂).ker.subtype ∘ₗ
    t.kernelEquiv.toLinearMap ∘ₗ LinearMap.inr ..

private def shiftD : D' →ₗ[ℝ] V :=
  - (s.columnEquiv.toLinearMap ∘ₗ LinearMap.inr .. ∘ₗ LinearMap.fst .. ∘ₗ
      s.cokernelEquiv.symm.toLinearMap ∘ₗ L.range.mkQ ∘ₗ C'.toLinearMap ∘ₗ
      t.columnEquiv.toLinearMap ∘ₗ LinearMap.inr ..)

private def totalColumns : ((U × U') × (D × D')) ≃ₗ[ℝ] (V × W) :=
  LinearEquiv.prodProdProdComm .. ≪≫ₗ up s.columnEquiv t.columnEquiv ((shiftU t).coprod (shiftD s t))

private theorem vTot_apply (u : U) (u' : U') (d : D) (d' : D') :
    totalColumns s t ((u, u'), (d, d')) =
      (s.columnEquiv (u, d) + (shiftU t u' + shiftD s t d'), t.columnEquiv (u', d')) := rfl

private theorem projTot (x : L.ker) (uu : U × U') :
    (totalKernel s t (x, uu)).val.2 = totalColumns s t (uu, 0) := by
  obtain ⟨u, w⟩ := uu
  change ((H).kerEquiv (t.kernelEquiv (s.kernelEquiv (x, u), w))).val.2 = totalColumns s t ((u, w), (0, 0))
  rw [kerEquiv_apply, vTot_apply, map_zero, add_zero]
  refine Prod.ext ?_ (t.proj _ w)
  change (t.kernelEquiv (s.kernelEquiv (x, u), w)).val.1.2 = _
  rw [show (s.kernelEquiv (x, u), w) = (s.kernelEquiv (x, u), 0) + (0, w) from
    Prod.ext (add_zero _).symm (zero_add _).symm, map_add]
  change (t.kernelEquiv (s.kernelEquiv (x, u), 0)).val.1.2 + shiftU t w = s.columnEquiv (u, 0) + shiftU t w
  rw [t.inc, s.proj]

private theorem shiftD_spec (d' : D') :
    L.range.mkQ (C (shiftD s t d')) + L.range.mkQ (C' (t.columnEquiv (0, d'))) =
      s.cokernelEquiv (0, t.cokernelEquiv (d', 0)) := by
  let z := L.range.mkQ (C' (t.columnEquiv (0, d')))
  change L.range.mkQ (C (-s.columnEquiv (0, (s.cokernelEquiv.symm z).1))) + z = _
  have hz : (s.cokernelEquiv.symm z).2 = t.cokernelEquiv (d', 0) :=
    (s.out _).trans (t.bdry 0 d')
  rw [map_neg, map_neg, s.bdry, ← hz, neg_add_eq_iff_eq_add, ← map_add,
      show ((s.cokernelEquiv.symm z).1, 0) + (0, (s.cokernelEquiv.symm z).2) = s.cokernelEquiv.symm z from
        Prod.ext (add_zero _) (zero_add _),
      LinearEquiv.apply_symm_apply]

private theorem bdryTot (u : U × U') (dd : D × D') :
    L.range.mkQ ((C.coprod C') (totalColumns s t (u, dd))) = totalCokernel s t (dd, 0) := by
  have hu : L.range.mkQ ((C.coprod C') (totalColumns s t (u, 0))) = 0 := by
    rw [← projTot s t 0 u]
    exact (kernelQuotient L (C.coprod C') (totalKernel s t (0, u))).property
  rw [show (u, dd) = (u, 0) + (0, dd) from Prod.ext (add_zero _).symm (zero_add _).symm,
      map_add, map_add, map_add, hu, zero_add]
  obtain ⟨d, d'⟩ := dd
  change L.range.mkQ ((C.coprod C') (totalColumns s t ((0, 0), (d, d')))) =
    s.cokernelEquiv (d, t.cokernelEquiv (d', (H).cokEquiv.symm 0))
  rw [vTot_apply, map_zero, zero_add, map_zero]
  change L.range.mkQ (C (s.columnEquiv (0, d) + shiftD s t d') + C' (t.columnEquiv (0, d'))) = _
  rw [map_add C, map_add, map_add, s.bdry, add_assoc, shiftD_spec, ← map_add,
    show (d, 0) + (0, t.cokernelEquiv (d', 0)) = (d, t.cokernelEquiv (d', 0)) from Prod.ext (add_zero _) (zero_add _)]

private def total : ColumnSplitting L (C.coprod C') (U × U') (D × D') where
  kernelEquiv := totalKernel s t
  columnEquiv := totalColumns s t
  cokernelEquiv := totalCokernel s t
  inc x := by
    change ((H).kerEquiv (t.kernelEquiv (s.kernelEquiv (x, 0), 0))).val = _
    rw [kerEquiv_apply, t.inc, s.inc]
    rfl
  proj := projTot s t
  bdry := bdryTot s t
  out y := by
    change (H).cokEquiv (t.cokernelEquiv.symm (s.cokernelEquiv.symm (L.range.mkQ y)).2).2 = _
    rw [s.out, t.out, cokEquiv_mkQ]
    rfl

/-! ### Signs -/

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

private theorem kOrientation (hl : L.IsFredholm) (k : LinearOrientation L.ker)
    (u : LinearOrientation U) (u' : LinearOrientation U') :
    LinearOrientation.map (total s t).kernelEquiv (LinearOrientation.prod k (LinearOrientation.prod u u')) =
      LinearOrientation.map (H).kerEquiv (LinearOrientation.map t.kernelEquiv (LinearOrientation.prod (LinearOrientation.map s.kernelEquiv (LinearOrientation.prod k u)) u')) := by
  have := hl.ker_finiteDimensional
  have := s.fdU
  have := t.fdU
  dsimp only [total, totalKernel]
  simp only [LinearOrientation.map_trans_apply, LinearOrientation.map_prodAssoc_symm, LinearOrientation.map_prodCongr,
    LinearOrientation.map_refl, SignEquiv.refl_apply]

private theorem qOrientation (hl : L.IsFredholm)
    (d : LinearOrientation D) (d' : LinearOrientation D') (c : LinearOrientation (F ⧸ (L₂).range)) :
    LinearOrientation.map (total s t).cokernelEquiv (LinearOrientation.prod (LinearOrientation.prod d d') (LinearOrientation.map (H).cokEquiv c)) =
      LinearOrientation.map s.cokernelEquiv (LinearOrientation.prod d (LinearOrientation.map t.cokernelEquiv (LinearOrientation.prod d' c))) := by
  have := s.fdD
  have := t.fdD
  have := ((hl.coprod C).coprod C').cok_finiteDimensional
  have := (hl.coprod (C.coprod C')).cok_finiteDimensional
  dsimp only [total, totalCokernel]
  simp only [LinearOrientation.map_trans_apply, LinearOrientation.map_prodCongr, LinearOrientation.map_symm_map,
    LinearOrientation.map_refl, SignEquiv.refl_apply, LinearOrientation.map_prodAssoc]

private theorem vOrientation (u : LinearOrientation U) (u' : LinearOrientation U')
    (d : LinearOrientation D) (d' : LinearOrientation D') :
    LinearOrientation.map (total s t).columnEquiv (LinearOrientation.prod (LinearOrientation.prod u u') (LinearOrientation.prod d d')) =
      ((-1 : ℤˣ) ^ (finrank ℝ U' * finrank ℝ D)) •
        LinearOrientation.prod (LinearOrientation.map s.columnEquiv (LinearOrientation.prod u d)) (LinearOrientation.map t.columnEquiv (LinearOrientation.prod u' d')) := by
  have := s.fdU
  have := s.fdD
  have := t.fdU
  have := t.fdD
  dsimp only [total, totalColumns]
  rw [LinearOrientation.map_trans_apply, LinearOrientation.map_prodProdProdComm, SignEquiv.map_smul, map_up]

include s t in
private theorem signs (hl : L.IsFredholm) :
    finrank ℝ U' * finrank ℝ D +
      (finrank ℝ (F ⧸ L.range) * finrank ℝ U +
       finrank ℝ (F ⧸ (L.coprod C).range) * finrank ℝ U') =
    finrank ℝ (F ⧸ L.range) * finrank ℝ (U × U') := by
  have := s.fdU
  have := s.fdD
  have := t.fdU
  have := (hl.coprod C).cok_finiteDimensional
  rw [finrank_prod, mul_add, ← s.cokernelEquiv.finrank_eq, finrank_prod, add_mul _ _ (finrank ℝ U')]
  ac_rfl

end ColumnSplitting

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

include s t in
private theorem assoc_aux (hl : L.IsFredholm) (o : DetOrientation L) (v : LinearOrientation V)
    (w : LinearOrientation W) :
    map (L₂) (Lₐ) (ContinuousLinearEquiv.prodAssoc ℝ E V W) (.id ..)
        (augment (L.coprod C) C' (augment L C o v) w) =
      augment L (C.coprod C') o (LinearOrientation.prod v w) := by
  -- Arrange a compatible presentation.
  obtain ⟨k, u, d, c₁, rfl, rfl⟩ := s.exists_repr o v
  let d' := LinearOrientation.pos D'
  obtain ⟨c₁, rfl⟩ := (LinearOrientation.map t.cokernelEquiv).surjective c₁
  obtain ⟨c, rfl⟩ := (LinearOrientation.prod d').surjective c₁
  obtain ⟨w, rfl⟩ := (LinearOrientation.map t.columnEquiv).surjective w
  obtain ⟨u', hw⟩ := (LinearOrientation.prod.flip d').surjective w
  rw [SignEquiv.flip_apply] at hw
  subst w
  -- The single augmentation formula, on the RHS up to the shuffle sign.
  have ht := augment_pair hl (s.total t) k (LinearOrientation.prod u u') (LinearOrientation.prod d d')
    (LinearOrientation.map (H).cokEquiv c)
  rw [s.kOrientation t hl, s.qOrientation t hl, s.vOrientation t, SignEquiv.map_smul] at ht
  -- Two augmentations and map on LHS. Equality since signs match.
  apply smul_left_cancel ((-1 : ℤˣ) ^ (finrank ℝ U' * finrank ℝ D))
  rw [ht, augment_pair hl s, SignEquiv.map_smul, SignEquiv.smul_apply, augment_pair (hl.coprod C) t,
      SignEquiv.map_smul, SignEquiv.map_smul, map_pair' (H),
      ← mul_smul, ← mul_smul, mul_assoc, ← uzpow_add, ← uzpow_add, s.signs t hl]

/-- Adding two batches of columns successively agrees with adding the combined batch. -/
public theorem augment_assoc (hl : L.IsFredholm) (C : V →L[ℝ] F) (C' : W →L[ℝ] F)
    (o : DetOrientation L) (v : LinearOrientation V) (w : LinearOrientation W) :
    map ((L.coprod C).coprod C') (L.coprod (C.coprod C'))
        (ContinuousLinearEquiv.prodAssoc ℝ E V W) (.id ..)
        (augment (L.coprod C) C' (augment L C o v) w) =
      augment L (C.coprod C') o (LinearOrientation.prod v w) := by
  obtain ⟨s⟩ := ColumnSplitting.exists_canonical L C
  obtain ⟨t⟩ := ColumnSplitting.exists_canonical (L.coprod C) C'
  exact assoc_aux s t hl o v w

/-! ### Swapping columns -/

public section

section

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Swap two column parameters. -/
@[expose] def swapColumns (E V W : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((E × V) × W) ≃L[ℝ] ((E × W) × V) :=
  (ContinuousLinearEquiv.prodAssoc ..).trans <|
    (ContinuousLinearEquiv.prodCongr (.refl ..) (.prodComm ..)).trans
      (ContinuousLinearEquiv.prodAssoc ..).symm

theorem quasi_swapColumns (L : E →L[ℝ] F) (C : V →L[ℝ] F) (C' : W →L[ℝ] F) :
    ((L.coprod C).coprod C').IsQuasiIso ((L.coprod C').coprod C)
      (swapColumns E V W) (.id ..) :=
  IsQuasiIso.of_bijective (swapColumns E V W).bijective Function.bijective_id
    (fun _ => add_right_comm _ _ _)

end

/-- Swapping columns incurs the Koszul sign on their dimensions. -/
theorem augment_swap (hl : L.IsFredholm) (C : V →L[ℝ] F) (C' : W →L[ℝ] F)
    (o : DetOrientation L) (v : LinearOrientation V) (w : LinearOrientation W) :
    map ((L.coprod C).coprod C') ((L.coprod C').coprod C) (swapColumns E V W) (.id ..)
        (augment (L.coprod C) C' (augment L C o v) w) =
      ((-1 : ℤˣ) ^ (finrank ℝ V * finrank ℝ W)) •
        augment (L.coprod C') C (augment L C' o w) v := by
  let r := (ContinuousLinearEquiv.prodComm ℝ V W).toContinuousLinearMap
  have hr : Function.Bijective r := (ContinuousLinearEquiv.prodComm ℝ V W).bijective
  have comm (v) : C'.coprod C (r v) = (ContinuousLinearMap.id ℝ F) (C.coprod C' v) :=
    add_comm _ _
  have hm : LinearOrientation.fmap r.toLinearMap = LinearOrientation.map (.prodComm ℝ V W) :=
    LinearOrientation.fmap_toLinearMap _
  apply (map _ (L.coprod (C'.coprod C))
    (ContinuousLinearEquiv.prodAssoc ℝ E W V) (.id ..)).injective
  rw [SignEquiv.map_smul, augment_assoc hl,
    ← map_comp (quasi_swapColumns L C C') (quasi_assoc L C' C)]
  have e :
      (ContinuousLinearEquiv.prodAssoc ℝ E W V).toContinuousLinearMap.comp
          (swapColumns E V W).toContinuousLinearMap =
        ((ContinuousLinearMap.id ℝ E).prodMap r).comp
          (ContinuousLinearEquiv.prodAssoc ℝ E V W).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [e, map_comp (quasi_assoc L C C') ((IsQuasiIso.refl L).coprod hr comm),
      augment_assoc hl, map_augment hl (.refl L) hr comm,
      map_refl, hm, LinearOrientation.map_prodComm, SignEquiv.map_smul]

end
end DetOrientation
end
end Yamabe.Fredholm

end OAI
