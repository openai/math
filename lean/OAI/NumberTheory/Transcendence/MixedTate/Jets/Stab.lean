module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Full
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Tensor
import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumSymplectic
import OAI.NumberTheory.Transcendence.Exponential.CM.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Integral symplectic stabilizer

The subgroup of Sp(ℤ) preserving the slice acts via symplectic
conjugation on symH. Conversely, the derived integral points are
integral symplectic matrices.

For every integral stabilizer element γ, transitivity on the slice
gives an element b of the derived group such that γ b stabilizes
the base point; thus we can take γ b in a fixed compact set. Apply
the tensor compactness lemma. It follows that fullLevel and symLevel
are commensurable, completing the level commensurability proof.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Matrix Exponential.Siegel Groups

variable {g : ℕ} {τ : Mat g}

private def mat : Gamma g →* GL (Idx g) ℂ where
  toFun γ := (γ.mx_unit ℂ).unit
  map_one' := Units.ext (Gamma.one_mx ℂ)
  map_mul' γ δ := Units.ext (γ.mul_mx δ ℂ)

private lemma mat_int (γ : Gamma g) :
    mat γ ∈ (GeneralLinearGroup.map (algebraMap ℤ ℂ)).range :=
  ⟨γ.unit.unit, Units.ext rfl⟩

private lemma conj_mat (γ : Gamma g) (h : IsSiegel τ) :
    conjH (mat γ) (symH τ) = symH (γ⁻¹.act τ) := by
  funext s
  apply Units.ext
  rw [symH_val (γ⁻¹.siegel h), conjH, Units.val_mul, Units.val_mul, symH_val h, HMatrix.conj,
    γ⁻¹.C_act h, Gamma.ad_apply, inv_inv, cx_mul, cx_mul, Gamma.cx_mx, Gamma.cx_mx, ← map_inv]
  rfl

variable {L : Subgroup (GL (Idx g) ℂ)}

private lemma symLevel_le [Domains] (d : SymGroup L τ) :
    symLevel L ≤ fullLevel (lieLoc L) := by
  rintro e ⟨a,ha,he⟩
  obtain ⟨hx,y,hy⟩ := derInt_mem.mp ha
  have hy' : ix ℂ y.val = a.val.val := congrArg Units.val hy
  let γ : Gamma g := ⟨y.val, SymplecticGroup.mem_iff'.mpr (by
    apply ix_injective ℂ
    rw [ix_mul, ix_mul, ix_transpose, ix_J, hy', Domains.sym_der d hx])⟩
  have eq : mat γ = a.val := Units.ext hy'
  beta_reduce at he
  refine ⟨γ⁻¹, fun t => ?_⟩
  exact (symH_inv (e t).prop.1).symm.trans
    (by rw [← he, ← eq, conj_mat γ t.prop.1, symH_inv (γ⁻¹.siegel t.prop.1)])

open scoped ComplexOrder


-- Compact unitary group lemma from Exponential.Fields.AbCompact (private there).
open scoped MatrixOrder Matrix.Norms.L2Operator in
public lemma unitary_compact {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (h : H.PosDef) :
    IsCompact {g : GL n ℂ | g.valᴴ * H * g.val = H} := by
  apply Units.isOpenEmbedding_val.isEmbedding.isCompact_iff.mpr
  rw [show Units.val '' {g : GL n ℂ | g.valᴴ * H * g.val = H} = {x | xᴴ * H * x = H} by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (Set.Subset.refl _)) ?_
    intro x (hx : _ = H)
    have hu := h.isUnit
    rw [← hx] at hu
    exact ⟨(isUnit_of_mul_isUnit_right hu).unit, hx, rfl⟩]
  obtain ⟨_, ⟨B, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    h.isStrictlyPositive
  refine (isCompact_closedBall 0 (‖(B⁻¹).val‖ * Real.sqrt ‖H‖)).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro x (hx : _ = H)
  have ex : star (B.val * x) * (B.val * x) = H := by
    rw [star_mul, ← mul_assoc, mul_assoc (star x), ← e]
    exact hx
  have he := congrArg norm ex
  rw [CStarRing.norm_star_mul_self] at he
  rw [Metric.mem_closedBall, dist_zero_right, ← he, Real.sqrt_mul_self (norm_nonneg _)]
  exact le_trans (by rw [Units.inv_mul_cancel_left]) (norm_mul_le ..)


private lemma fix_mem (h : IsSiegel τ)
    (u : GL (Idx g) ℂ)
    (tr : u.valᴴ * J (Fin g) ℂ * u.val = J (Fin g) ℂ)
    (he : conjH u (symH τ) = symH τ) :
    u.valᴴ * cx (H τ) * u.val = cx (H τ) := by
  have hu := congrArg Units.val (congrFun he deligneI)
  rw [conjH, Units.val_mul, Units.val_mul, symH_I h] at hu
  have hc : cx (C τ) * u.val = u.val * cx (C τ) := by
    calc
      _ = _ := congrArg (· * u.val) hu.symm
      _ = _ := by simp [mul_assoc]
  rw [H, cx_mul, cx_J, ← mul_assoc, mul_assoc _ (cx (C τ)), hc,
    ← mul_assoc _ u.val, tr]

private lemma stab_vle [Domains] (d : SymGroup L τ) :
    VLe ((stab (lieLoc L)).map mat) ⁅L,L⁆ := by
  have hp : (cx (H τ)).PosDef := (Exponential.posDef_map_ofReal_iff _).mpr d.siegel.H_pos
  refine d.qred.vle_der _ ?_ (unitary_compact hp) ?_
  · rintro _ ⟨γ,-,rfl⟩
    exact mat_int γ
  rintro _ ⟨γ,⟨e,hγ⟩,rfl⟩
  obtain ⟨u,hu⟩ := e.surjective ⟨τ,Domains.sym_loc d⟩
  obtain ⟨b,hb,hr,he⟩ := Domains.sym_transitive d u.prop
  refine ⟨b,hb,fix_mem d.siegel _ ?_ ?_⟩
  · have hb' : b.valᴴ = b.valᵀ :=
      congrArg (fun c : GL (Idx g) ℂ => c.valᵀ) (real_point.mp hr)
    rw [Units.val_mul, conjTranspose_mul, hb']
    change b.valᵀ * (γ.mx ℂ)ᴴ * _ * (γ.mx ℂ * b.val) = _
    rw [γ.conjTranspose_mx, mul_assoc b.valᵀ, ← mul_assoc _ (γ.mx ℂ),
      mul_assoc b.valᵀ, γ.mx_J', Domains.sym_der d hb]
  · rw [conjH_mul, he, conj_mat γ u.prop.1, ← hγ, hu]

private lemma full_comm [Domains] (d : SymGroup L τ) :
    (fullLevel (lieLoc L)).Commensurable (symLevel L) := by
  refine VLe.commensurable_of_le ?_ (symLevel_le d)
  rw [← stabAction_range, MonoidHom.range_eq_map, VLe.map_iff]
  let i := (stab (lieLoc L)).subtype
  have h : VLe ⊤ (⁅L,L⁆.comap (mat.comp i)) := by
    rw [← VLe.map_iff, ← Subgroup.map_map, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
    exact stab_vle d
  refine h.trans_le (fun γ hγ => ?_)
  refine ⟨⟨mat γ.val,L.commutator_le_self hγ⟩, derInt_mem.mpr ⟨hγ,mat_int _⟩, fun t => ?_⟩
  change conjH (mat γ.val) (symH t.val) = symH (stabAction _ γ t).val
  rw [conj_mat _ t.prop.1, stabAction_apply]

public lemma Adapter.level_comm [Arith.Hermite] [Domains]
    {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    {x : HMap n} (A : Adapter G x g) {Γ : Subgroup G} (ha : Arithmetic Γ) :
    (A.level Γ).Commensurable (fullLevel A.D) :=
  (A.comm_symLevel ha).trans (full_comm A.sym).symm

end OAI.NumberTheory.Transcendence.MixedTate.Jets
