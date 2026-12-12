module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.NumberTheory.Transcendence.Groups.Affine.Descent

/-!
# Opposite Tate systems

If Y has trivial action on the norm-one torus, the kernel of the
projection of the joint group on Y contains enough to approximate
the MT group of X, up to scalars in the pure case.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Multiplicative saturated subgroup (allowing scalars). -/
def radial (H : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) where
  carrier := {g | ∃ (c : ℂˣ), ∃ h ∈ H, g = c • h}
  mul_mem' := by
    rintro _ _ ⟨_,_,hx,rfl⟩ ⟨_,_,hy,rfl⟩
    exact ⟨_,_,H.mul_mem hx hy,gl_smul_mul_smul ..⟩
  one_mem' := ⟨1,_,H.one_mem,(one_smul _ _).symm⟩
  inv_mem' := by
    rintro _ ⟨_,_,hx,rfl⟩
    exact ⟨_,_,H.inv_mem hx,gl_smul_inv ..⟩

theorem DefinedOver.radial {K : Type} [Field K] [Algebra K ℂ] {H : Subgroup (GL n ℂ)}
    (hd : DefinedOver K (SetLike.coe H)) :
    DefinedOver K (SetLike.coe (radial H)) := by
  rintro σ hσ _ ⟨c,h,hh,rfl⟩
  rw [twist_gl_eq_map, gl_map_smul, ← twist_gl_eq_map]
  exact ⟨_,_,hd σ hσ hh,rfl⟩

/-- Density in MT(X), up to scalars. It suffices that the X torus action
is projectively covered by torus elements acting trivially on Y. -/
theorem RSys.radial_dense (X : HSys n) (Y : HSys m)
    (h : ∀ t, ∃ c : ℂˣ, ∃ s, X.T t = c • X.T s ∧ Y.T s = 1) :
    SetLike.coe (X.mt id) ⊆
      zClosure {g | ∃ c : ℂˣ, ∃ u, (u,1) ∈ X.joint Y ∧
        IsRationalPoint qbar u ∧ g = c • u} := by
  let H := (X.joint Y).comap (MonoidHom.inl _ _)
  have hd : DefinedOver ℚ (SetLike.coe H) := by
    intro σ hσ g hg
    have := X.definedOver_joint Y σ hσ (show (g,1) ∈ X.joint Y from hg)
    change (twist σ g,1) ∈ X.joint Y
    simpa using this
  have hc : ZClosed (SetLike.coe H) :=
    (X.zClosed_joint Y).preimage (regular_id.prodMk regular_const)
  have le : X.mt id ≤ zSubgroupClosure (SetLike.coe (radial H)) := by
    refine X.mt_minimal id (zClosed_zSubgroupClosure _) ?_ (fun t => ?_)
    · rw [coe_zSubgroupClosure]
      exact hd.radial.zClosure
    · obtain ⟨c,s,e,one⟩ := h t
      have hmem := X.T_mem_joint Y s
      rw [one] at hmem
      exact subset_zSubgroupClosure _ ⟨c,_,hmem,e⟩
  apply Set.Subset.trans (SetLike.coe_subset_coe.mpr le)
  rw [coe_zSubgroupClosure]
  refine zClosure_minimal ?_ zClosed_zClosure
  rintro _ ⟨c,u,hu,rfl⟩
  have hr : Regular (fun u : GL n ℂ => c • u) := by
    simp only [gl_smul_eq_scalar]
    exact regular_const.mul regular_id
  apply hr.mapsTo_zClosure _ ((hc.zClosure_isRationalPoint (hd.of_rat qbar)).ge hu)
  exact fun _ hm => ⟨c,_,hm.1,hm.2,rfl⟩

end OAI.NumberTheory.Transcendence.Groups
