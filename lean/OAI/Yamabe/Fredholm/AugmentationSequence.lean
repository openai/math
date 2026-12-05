module

public import OAI.Yamabe.Fredholm.DeterminantOrientation

namespace OAI

/-! The exact sequence for finite-column augmentation and splittings. -/

open Function

noncomputable section

namespace Yamabe.Fredholm.DetOrientation

private theorem split_exact {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℝ A] [Module ℝ B] [Module ℝ C]
    {i : A →ₗ[ℝ] B} {p : B →ₗ[ℝ] C}
    (hi : Injective i) (h : Function.Exact i p) (hp : Surjective p) :
    ∃ e : (A × C) ≃ₗ[ℝ] B, (∀ a, e (a, 0) = i a) ∧ (∀ b, (e.symm b).2 = p b) := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hp)
  obtain ⟨e, he, he'⟩ := h.splitSurjectiveEquiv hi ⟨s, hs⟩
  exact ⟨e.symm, fun a => by rw [he]; rfl, fun b => by rw [he']; rfl⟩

public section

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (L : E →L[ℝ] F) (C : V →L[ℝ] F)

namespace ColumnSplitting

abbrev δ : V →ₗ[ℝ] F ⧸ L.range := L.range.mkQ.comp C.toLinearMap

@[expose] def kernelInclusion : L.ker →ₗ[ℝ] (L.coprod C).ker where
  toFun x := ⟨(x, 0), show L x + C 0 = 0 by rw [map_zero, add_zero]; exact x.property⟩
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero _).symm)
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (smul_zero _).symm)

theorem kIn_injective : Injective (kernelInclusion L C) :=
  fun _ _ h => Subtype.ext (congrArg (fun p => p.val.1) h)

@[expose] def kernelQuotient : (L.coprod C).ker →ₗ[ℝ] (δ L C).ker where
  toFun x := ⟨x.val.2, by
    refine (Submodule.Quotient.mk_eq_zero L.range).mpr ⟨-x.val.1, ?_⟩
    change L (-x.val.1) = C x.val.2
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_right x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kQuo_surjective : Surjective (kernelQuotient L C) := by
  rintro ⟨v, hv⟩
  obtain ⟨e, he⟩ := (Submodule.Quotient.mk_eq_zero L.range).mp hv
  refine ⟨⟨(-e, v), ?_⟩, rfl⟩
  change L (-e) + C v = 0
  change L e = C v at he
  rw [map_neg, he, neg_add_cancel]

theorem exact_kIn_kQuo : Function.Exact (kernelInclusion L C) (kernelQuotient L C) := by
  rintro ⟨⟨e, v⟩, h⟩
  constructor
  · intro h'
    obtain rfl : v = 0 := congrArg Subtype.val h'
    change L e + C 0 = 0 at h
    rw [map_zero, add_zero] at h
    exact ⟨⟨e, h⟩, rfl⟩
  · rintro ⟨x, hx⟩
    rw [← hx]
    rfl

theorem exact_v : Function.Exact (δ L C).ker.subtype (δ L C).rangeRestrict := by
  intro v
  constructor
  · intro h
    exact ⟨⟨v, congrArg Subtype.val h⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact Subtype.ext k.property

def cokernelQuotient : F ⧸ L.range →ₗ[ℝ] F ⧸ (L.coprod C).range :=
  L.range.liftQ (L.coprod C).range.mkQ (by
    rintro _ ⟨e, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(e, 0), ?_⟩
    change L e + C 0 = L e
    rw [map_zero, add_zero])

theorem qQuo_mkQ (f : F) :
    cokernelQuotient L C (L.range.mkQ f) = (L.coprod C).range.mkQ f := by unfold cokernelQuotient; rfl

theorem qQuo_surjective : Surjective (cokernelQuotient L C) := by
  intro y
  obtain ⟨f, rfl⟩ := (L.coprod C).range.mkQ_surjective y
  exact ⟨_, qQuo_mkQ ..⟩

theorem exact_q : Function.Exact (δ L C).range.subtype (cokernelQuotient L C) := by
  intro x
  constructor
  · obtain ⟨f, rfl⟩ := L.range.mkQ_surjective x
    intro h
    rw [qQuo_mkQ] at h
    obtain ⟨⟨e, v⟩, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    refine ⟨(δ L C).rangeRestrict v, ?_⟩
    change L.range.mkQ (C v) = L.range.mkQ (L e + C v)
    have he : L.range.mkQ (L e) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨e, rfl⟩
    rw [map_add, he, zero_add]
  · rintro ⟨⟨_, v, rfl⟩, rfl⟩
    change cokernelQuotient L C (L.range.mkQ (C v)) = 0
    rw [qQuo_mkQ]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(0, v), ?_⟩
    change L 0 + C v = C v
    rw [map_zero, zero_add]

theorem exists_canonical : Nonempty (ColumnSplitting L C (δ L C).ker (δ L C).range) := by
  obtain ⟨k, hk, hk'⟩ := split_exact (kIn_injective L C) (exact_kIn_kQuo L C) (kQuo_surjective L C)
  have hvs : Surjective (δ L C).rangeRestrict := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  obtain ⟨v, hv, hv'⟩ := split_exact (Submodule.subtype_injective _) (exact_v L C) hvs
  obtain ⟨q, hq, hq'⟩ :=
    split_exact (Submodule.subtype_injective _) (exact_q L C) (qQuo_surjective L C)
  exact ⟨{
    kernelEquiv := k, columnEquiv := v, cokernelEquiv := q
    inc := fun x => by rw [hk]; rfl
    proj := fun x u => by
      have h := hk' (k (x, u))
      rw [LinearEquiv.symm_apply_apply] at h
      rw [hv]
      exact congrArg Subtype.val h.symm
    bdry := fun u d => by
      have h := hv' (v (u, d))
      rw [LinearEquiv.symm_apply_apply] at h
      rw [hq]
      exact congrArg Subtype.val h.symm
    out := fun f => by rw [hq', qQuo_mkQ]
  }⟩

end ColumnSplitting
end
end Yamabe.Fredholm.DetOrientation

end

end OAI
