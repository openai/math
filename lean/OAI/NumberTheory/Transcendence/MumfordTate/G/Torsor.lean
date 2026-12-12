module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConclusionDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.D.Kernel
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Groups.RSys.Generic
import OAI.NumberTheory.Transcendence.Groups.RSys.Torsor
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import OAI.NumberTheory.Transcendence.Fields.Core

/-!
# Genericity and torsors

* Criterion for genericity from D and arithmetic comparison.
* Dimension and the torsor over qbar.
* `TorsorComparison` results.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MumfordTate Matrix

variable {K : IntermediateField ℚ ℂ}
variable {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}

lemma mul_rho_mem_zClosureOver_of_kernel (h : ∀ e, (X.eval e).KernelLemma) (ℓ σ) :
    X.P * X.rho ℓ σ ∈ zClosureOver K {X.P} := by
  apply (zInducing_glEntries.mem_zClosureOver_iff_polynomial equivariantOver_glEntries).mpr
  intro p hp
  obtain ⟨e, u, he⟩ := exists_coeff_polys.{0,0} n p.totalDegree
  obtain ⟨v, hv⟩ := he K p le_rfl
  rw [hv, map_mul, Units.val_mul, ← mulVec_mulVec]
  refine h e _ _ ?_ ?_ ?_ ℓ σ
  · intro τ hτ
    exact funext fun i => hτ (v i)
  · intro τ _
    exact funext fun i => map_intCast τ (u i)
  · exact (hv ℂ X.P).symm.trans (hp _ rfl)

lemma ArithmeticComparison.generic_of_kernel (hc : X.ArithmeticComparison)
    (h : ∀ e, (X.eval e).KernelLemma) : X.Generic := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [generic_iff_forall, ← hc.etGroup_eq ℓ]
  exact hc.etale.etGroup_subset
    (zClosed_zClosureOver.preimage (regular_const.mul regular_id))
    (mul_rho_mem_zClosureOver_of_kernel h ℓ)

lemma relationLocus_eq (F : Type) [Field F] [Algebra F ℂ] (s : Set (GL n ℂ)) :
    relationLocus F s = zClosureOver F s := by
  ext x
  rw [zInducing_glEntries.mem_zClosureOver_iff_polynomial equivariantOver_glEntries]
  simp only [relationLocus, Set.mem_ofPred, mem_GLRelations]

open IntermediateField in
private lemma trdeg_matrixField_eq_of_acl {L : IntermediateField ℚ ℂ}
    (p : GL n ℂ) (h : K.acl = L.acl) :
    Algebra.trdeg K (matrixField K p) = Algebra.trdeg L (matrixField L p) := by
  unfold matrixField
  rw [← relDegree_adjoinSet, ← relDegree_adjoinSet, adjoinSet_eq, adjoinSet_eq,
    relDegree_sup, relDegree_sup]
  rw [← acl_relDegree, h, acl_relDegree]

variable [NumberField K]

open IntermediateField in
lemma trdeg_matrixField_qbar (K : IntermediateField ℚ ℂ) [NumberField K] (p : GL n ℂ) :
    Algebra.trdeg K (matrixField K p) = Algebra.trdeg qbar (matrixField qbar p) := by
  apply trdeg_matrixField_eq_of_acl
  refine le_antisymm (acl_mono (nf_le_qbar K)) (acl_le_acl.mpr ?_)
  exact acl_bot.ge.trans (acl_mono bot_le)

namespace Comparison

variable (h : X.Comparison)
include h

set_option backward.isDefEq.respectTransparency false in
lemma jump_mem_mt {σ : GalC} (hσ : Fixes σ qbar) : X.jump σ ∈ X.mt RI.hod := by
  have hk : Fixes σ K := fun x => hσ ⟨_, nf_le_qbar K x.prop⟩
  have hr : hk.resGK = 1 := by
    ext x
    exact (galCRes_coe σ x).trans (hσ x)
  have hj := h.jump_component ⟨2, Nat.prime_two⟩ hk
  rwa [hr, h.etale.map_one, mul_one, Subgroup.inv_mem_iff, ← h.mt_eq] at hj

lemma group_restrict_qbar : (X.restrict qbar RI.hod).group = X.mt RI.hod := by
  let H := X.restrict qbar RI.hod
  refine le_antisymm ?_ (H.mt_le_group id)
  exact H.group_le (X.zClosed_mt _) (X.definedOver_mt _)
    (X.T_mem_mt _) (fun _ => h.jump_mem_mt)

lemma zdim_group_qbar_locus :
    zdim (SetLike.coe X.group) = zdim (zClosureOver qbar {X.P}) :=
  Nat.cast_injective (R := Cardinal.{0}) (h.generic.trdeg.symm.trans
    ((trdeg_matrixField_qbar K X.P).trans (trdeg_matrixField qbar X.P)))

end Comparison

lemma generic_of_irred_dim
    {k : IntermediateField ℚ ℂ} {I : Type*} (Y : RSys k I n)
    (hz : ZIrreducible (SetLike.coe Y.group))
    (hd : zdim (SetLike.coe Y.group) ≤ zdim (zClosureOver k {Y.P})) :
    Y.Generic := by
  have hi : ZIrreducible Y.torsor := by
    rw [Y.torsor_eq_image]
    exact hz.image (regular_const.mul regular_id)
  exact hi.eq_of_zdim_le zClosed_zClosureOver ⟨_, subset_zClosureOver rfl⟩
    Y.zClosureOver_P_subset (Y.zdim_torsor.le.trans hd)

namespace Comparison
variable (h : X.Comparison)
include h

lemma generic_restrict_qbar : (X.restrict qbar RI.hod).Generic := by
  refine generic_of_irred_dim _ ?_ ?_
  · rw [h.group_restrict_qbar, h.mt_eq]
    exact zIrreducible_zIdentityComponent _
  · rw [restrict_P, h.group_restrict_qbar]
    exact (zdim_mono (X.mt_le_group RI.hod)).trans h.zdim_group_qbar_locus.le

lemma generic_qbar :
    zClosureOver qbar {X.P} = {q | X.P⁻¹ * q ∈ X.mt RI.hod} := by
  rw [← h.group_restrict_qbar]
  exact h.generic_restrict_qbar

lemma pp_mem (p ι) : X.pp p ι ∈ zClosureOver qbar {X.P} := by
  rw [h.generic_qbar, h.mt_eq, Set.mem_ofPred, ← X.T_pad]
  exact h.pad_mem p ι

lemma trdeg_qbar :
    Algebra.trdeg qbar (matrixField qbar X.P) = zdim (SetLike.coe (X.mt RI.hod)) := by
  rw [← h.group_restrict_qbar]
  exact h.generic_restrict_qbar.trdeg

end Comparison

section
attribute [local instance high] zariski

lemma connectedComponentIn_torsor
    {k : IntermediateField ℚ ℂ} {I : Type*} (Y : RSys k I n) :
    connectedComponentIn Y.torsor Y.P =
      {q | Y.P⁻¹ * q ∈ zIdentityComponent Y.group} := by
  ext q
  rw [Set.mem_ofPred, ← SetLike.mem_coe, coe_zIdentityComponent]
  have eq : (Y.P⁻¹ * ·) '' Y.torsor = SetLike.coe Y.group := by
    rw [Y.torsor_eq_image, Set.image_image]
    simp
  have hc (a : GL n ℂ) : Continuous (a * ·) :=
    (regular_const.mul regular_id).continuous
  constructor
  · intro hq
    simpa only [eq, inv_mul_cancel] using
      (hc Y.P⁻¹).continuousOn.mapsTo_connectedComponentIn Y.P_mem_torsor hq
  · intro hq
    simpa only [← Y.torsor_eq_image, mul_one, mul_inv_cancel_left] using
      (hc Y.P).continuousOn.mapsTo_connectedComponentIn (s := SetLike.coe Y.group) Y.group.one_mem hq

end

lemma Comparison.torsorComparison (h : X.Comparison) : X.TorsorComparison where
  locus := (relationLocus_eq ..).symm
  generic := h.generic
  locus_qbar := (relationLocus_eq ..).symm
  generic_qbar := h.generic_qbar
  component := by rw [h.generic, connectedComponentIn_torsor, h.generic_qbar, h.mt_eq]
  pp_mem := h.pp_mem
  trdeg := (trdeg_matrixField_qbar K X.P).trans h.trdeg_qbar
  trdeg_qbar := h.trdeg_qbar

end OAI.NumberTheory.Transcendence.Groups.RSys
