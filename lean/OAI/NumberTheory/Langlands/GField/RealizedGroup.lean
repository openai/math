module

public import OAI.NumberTheory.Langlands.GField.Realized

/-! # Embedding of the realized Galois group -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GField

variable {p : ℕ} [Fact p.Prime]
variable (F : GField) (α : ClosureHom ℚ ℚ_[p])

open IntermediateField

private lemma exists_inc (t : Gal(F.rvExt α/ℚ_[p])) :
    ∃ σ : F.G, ∀ x, F.rvEmb α (σ x) = t (F.rvEmb α x) := by
  obtain ⟨z,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgClosure ℚ_[p]) t
  refine ⟨F.localProj α z, fun x => Subtype.ext ?_⟩
  rw [AlgEquiv.restrictNormalHom_apply, val_rvEmb, val_rvEmb, localEmb_localProj]

public def rvInc : Gal(F.rvExt α/ℚ_[p]) →* F.G where
  toFun t := (exists_inc F α t).choose
  map_one' := by
    ext x
    exact (F.rvEmb α).injective ((exists_inc F α 1).choose_spec x)
  map_mul' t u := by
    ext x
    apply (F.rvEmb α).injective
    rw [AlgEquiv.mul_apply, (exists_inc F α (t*u)).choose_spec,
      (exists_inc F α t).choose_spec, (exists_inc F α u).choose_spec]
    rfl

public lemma rvEmb_rvInc (t x) :
    F.rvEmb α (F.rvInc α t x) = t (F.rvEmb α x) :=
  (exists_inc F α t).choose_spec x

public lemma rvInc_restrict (z : AbsGal ℚ_[p]) :
    F.rvInc α (z.restrictNormal _) = F.localProj α z := by
  ext x
  apply (F.rvEmb α).injective
  rw [rvEmb_rvInc]
  apply Subtype.ext
  rw [val_rvEmb,localEmb_localProj, ← val_rvEmb]
  exact z.restrictNormal_commutes (F.rvExt α) _

public lemma rvInc_injective : Function.Injective (F.rvInc α) := by
  rw [injective_iff_map_eq_one]
  intro t ht
  obtain ⟨z,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgClosure ℚ_[p]) t
  have hz : z ∈ (F.rvExt α).fixingSubgroup := by
    rw [rvExt_fix, MonoidHom.mem_ker, ← rvInc_restrict]
    exact ht
  exact ((F.rvExt α).mem_fixingSubgroup_iff ..).mp hz

public lemma rvInc_range : (F.rvInc α).range = (F.visible α).decomp ℚ := by
  rw [← range_localProj]
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    obtain ⟨z,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgClosure ℚ_[p]) t
    exact ⟨z,(rvInc_restrict ..).symm⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨_,rvInc_restrict ..⟩

variable {F} {K : GField}

public lemma rvEmb_incl (h : F ≤ K) (x) :
    K.rvEmb α (incl h x) =
      inclusion (show (F.rvExt α).toIntermediateField ≤ (K.rvExt α).toIntermediateField
        from rvExt_mono α h) (F.rvEmb α x) := by
  apply Subtype.ext
  have t : K.localEmb α (incl h x) = F.localEmb α x :=
    congrArg α.bar (emb_incl h x)
  exact (val_rvEmb ..).trans (t.trans ((coe_inclusion ..).trans (val_rvEmb ..)).symm)

public lemma rvInc_res (h : F ≤ K) (t : Gal(F.rvExt α/ℚ_[p])) (u : Gal(K.rvExt α/ℚ_[p]))
    (hres : let i := inclusion
              (show (F.rvExt α).toIntermediateField ≤ (K.rvExt α).toIntermediateField
                from rvExt_mono α h)
            ∀ x, i (t x) = u (i x)) :
    F.rvInc α t = res h (K.rvInc α u) := by
  ext x
  apply (incl h).injective
  apply (K.rvEmb α).injective
  rw [incl_res, rvEmb_rvInc, rvEmb_incl, rvEmb_incl, rvEmb_rvInc, hres]

end OAI.NumberTheory.Langlands.GField
