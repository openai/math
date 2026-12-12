module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Char
public import OAI.NumberTheory.Transcendence.Arith.Relative

/-!
# The field cut out by a character
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

namespace Char


variable {K L : IntermediateField ℚ ℂ} [NumberField K] (χ : Char (GK K))

/-- The fixed field of the kernel of `χ`. -/
def H : IntermediateField ℚ ℂ :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose

instance : NumberField χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.left

lemma le_H : K ≤ χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.left

lemma GKrel_H : GKrel K χ.H = χ.ker :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.right

instance : Algebra K χ.H := incAlg χ.le_H

instance : (GKrel K χ.H).Normal := by
  rw [χ.GKrel_H]
  infer_instance

instance : IsGalois K χ.H := galoisRel χ.le_H

lemma finrank_H : Module.finrank K χ.H = orderOf χ := by
  rw [χ.orderOf_eq χ.finiteIndex_ker, ← χ.GKrel_H]
  exact (index_GKrel χ.le_H).symm

lemma H_le_iff (h : K ≤ L) : χ.H ≤ L ↔ GKrel K L ≤ χ.ker := by
  rw [← χ.GKrel_H, GKrel_le_iff h]

lemma H_le_H_iff (ψ : Char (GK K)) : χ.H ≤ ψ.H ↔ ψ.ker ≤ χ.ker := by
  rw [χ.H_le_iff ψ.le_H, ψ.GKrel_H]

section

variable [Algebra.IsAlgebraic ℚ L] [(GKrel K L).Normal] (h : K ≤ L) (h' : χ.H ≤ L)

/-- Character on the relative Galois group of a Galois extension containing `χ.H`. -/
def onRel : letI := incAlg h; Gal(L/K) →* qbar :=
  letI := incAlg h
  (QuotientGroup.lift (GKrel K L) χ.toMonoidHom ((χ.H_le_iff h).mp h')).comp
    (galRelEquiv h).symm.toMulEquiv.toMonoidHom

@[simp] lemma onRel_restrictRel (g : GK K) : χ.onRel h h' (restrictRel h g) = χ g := by
  let := incAlg h
  change QuotientGroup.lift _ _ ((χ.H_le_iff h).mp h') ((galRelEquiv h).symm _) = _
  rw [← galRelEquiv_mk h, ContinuousMulEquiv.symm_apply_apply]
  rfl

end

/-- `χ` realized on the Galois group of `χ.H`. -/
def onH : Gal(χ.H/K) →* qbar :=
  χ.onRel χ.le_H le_rfl

@[simp] lemma onH_restrictRel (g : GK K) :
    χ.onH (restrictRel χ.le_H g) = χ g :=
  χ.onRel_restrictRel ..

lemma onH_injective : Function.Injective χ.onH := by
  refine (injective_iff_map_eq_one χ.onH).mpr fun s => ?_
  obtain ⟨g, rfl⟩ := restrictRel_surjective χ.le_H s
  rw [onH_restrictRel, ← MonoidHom.mem_ker, ker_restrictRel, GKrel_H]
  exact id

instance : IsCyclic Gal(χ.H/K) :=
  isCyclic_of_injective_ringHom χ.onH χ.onH_injective

lemma baseChange_H [NumberField L] (h : K ≤ L) :
    (GalChar.baseChange χ h).H = L ⊔ χ.H := by
  have hker : GKrel L (L ⊔ χ.H) = (GalChar.baseChange χ h).ker := by
    rw [GKrel_sup, GKrel_self, top_inf_eq]
    ext g
    change Subgroup.inclusion (GK_antitone h) g ∈ GKrel K χ.H ↔ _
    rw [GKrel_H]
    rfl
  exact le_antisymm (((GalChar.baseChange χ h).H_le_iff le_sup_left).mpr hker.le)
    ((GKrel_le_iff (GalChar.baseChange χ h).le_H).mp (by rw [hker, GKrel_H]))

end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
