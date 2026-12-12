module

public import OAI.NumberTheory.Transcendence.Eff.GaloisLift

/-! # Effective coset representatives for finite extensions -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

/-- Compute a finite left transversal modulo the subgroup also fixing L. -/
lemma can_GK_representatives [GQOrbit] : Can (
    ALL K L, nfData K ⟶ₑ nfData L ⟶ₑ
      SOME (n : ℕ) (f : Fin n → GK K),
        ensureE (∀ σ : GK K, ∃! i, ((f i)⁻¹ * σ).val ∈ GK L)
          (getE n ∧ₑ INPUT i : Fin n, getE ((f i).val : qbar → qbar))) := by
  eff_intro K L _ h
  eff_obtain l hl := h
  eff_obtain s hs := can_GK_orbit K l
  · eff
  · eff
  eff_obtain n e := can_equiv_fin s
  · eff
  eff_obtain f hf := can_choose_spec (Fin n) (fun _ => GK K)
    (fun i σ => l.map σ.val = (e i).val)
    (fun _ σ => getE (σ.val : qbar → qbar))
  · eff
  · eff_intro i
    eff_apply can_lift_GK K l (e i).val ((hs _).mp (e i).property) <;> eff
  eff_use n
  eff_use f
  eff_split
  · eff
  rw [hl]
  intro σ
  let t : s := ⟨l.map σ.val, (hs _).mpr ⟨σ,rfl⟩⟩
  refine (existsUnique_congr (q := fun i => e i = t) fun i => ?_).mpr
    ⟨e.symm t, e.apply_symm_apply t, fun _ h => e.injective (h.trans (e.apply_symm_apply t).symm)⟩
  rw [Subtype.ext_iff, ← hf, mem_GK_genField]
  change (l.map ((f i).val.symm ∘ σ.val) = l) ↔ l.map _ = l.map σ.val
  rw [List.map_eq_map_iff]
  conv_lhs => rhs; rw [← List.map_id l]
  rw [List.map_eq_map_iff]
  simp only [Function.comp_apply, id_eq, AlgEquiv.symm_apply_eq]
  exact forall_congr' fun _ => forall_congr' fun _ => eq_comm

end OAI.NumberTheory.Transcendence.Effective
