module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.InputDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.LineChevalley
public import OAI.NumberTheory.Transcendence.Groups.RSys.Weights
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
import OAI.NumberTheory.Transcendence.MumfordTate.G.Arithmetic
import OAI.NumberTheory.Transcendence.MumfordTate.G.Component
import OAI.NumberTheory.Transcendence.MumfordTate.G.CrWeights
import OAI.NumberTheory.Transcendence.MumfordTate.G.Finite
import OAI.NumberTheory.Transcendence.MumfordTate.G.Torsor
import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
import OAI.NumberTheory.Transcendence.Groups.RSys.PolarRed
import OAI.NumberTheory.Transcendence.Groups.RSys.Cyclic

/-!
# Main comparison proof

* From common monodromy, common rational comparisons on fixed vectors,
  filtered comparison, weight and character inputs: all groups over ℚ.
* Artin systems distinguish the components, giving arithmetic comparison.
  This passes to all base fields. Then genericity from kernel property.
* Hodge vectors: genericity implies the subobject they generate has trivial
  Hodge type. This forces finite group by Frobenius compatibility,
  integrality and purity in this weight, Galois density of Frobenius,
  and reductivity by polarization.
* Therefore MT gives the whole identity component.
-/

namespace OAI.NumberTheory.Transcendence

open Matrix MumfordTate Arith.Local Groups
open Groups.RSys

variable {n : Type} [DecidableEq n] [Fintype n]
variable {X : Sys ⊥ n}
variable {geo : GeoPred} {t : Sys ⊥ Unit} {φ : Phi}

namespace MumfordTate.G

public structure CoreHodgeAt (X : Sys ⊥ n) : Prop where
  exhausts : X.Exhausts RI.hod
  defined_F : DefinedOver (↥(⊥ : IntermediateField ℚ ℂ)) (SetLike.coe (X.FdR RI.hod 0))
  fixed {v : n → ℂ} : IsRationalPoint ℚ v → v ∈ X.W RI.hod 0 → v ∈ X.F RI.hod 0 →
    ∀ z, (X.T (.hod z)).val *ᵥ v = v
  line : X.TateOnLines RI.hod

/-- Auxiliary assembly node for Hodge background. -/
public class CoreHodge : Prop where
  at_system {n : Type} [DecidableEq n] [Fintype n] {X : Sys ⊥ n} :
    X.IsMHS RI.hod → CoreHodgeAt X

namespace Inputs

variable (H : Inputs geo t φ)
include H

lemma hodge [CoreHodge] (hx : geo ⊥ X) : CoreHodgeAt X :=
  CoreHodge.at_system (H.weights X hx).mhs

lemma etGroup_indep (hx : geo ⊥ X) (p ℓ) :
    X.etGroup p = X.etGroup ℓ := by
  obtain ⟨_, _, he⟩ := H.commonEt X hx
  exact (he p).trans (he ℓ).symm

lemma invariant [CoreHodge] (hx : geo ⊥ X) (p : Nat.Primes) (v)
    (hv : IsRationalPoint ℚ v) (het : ∀ σ, (X.rho p σ).val *ᵥ v = v) :
    X.IsInvariant v := by
  have hf ℓ σ : (X.rho ℓ σ).val *ᵥ v = v :=
    (H.etale X hx).etGroup_subset (zClosed_stabilizer_vec v) het
      ((H.etGroup_indep hx ℓ p).le (X.rho_mem_etGroup ℓ σ))
  have hb ℓ := H.fixedVector X hx ℓ v hv (hf ℓ)
  have hd := (hb p).1
  have hpp ℓ := (hb ℓ).2
  have wt : X.Weights RI.hod := ⟨(H.hodge hx).exhausts, (H.weights X hx).isSub_W⟩
  have hw : v ∈ X.W RI.hod 0 :=
    wt.mem_W_zero_of_fixed (H.valid ⊥)
      (fun w _ Y hs => H.crPure Y ((H.tens ⊥).subquotient hx hs) w)
      v ((H.valid ⊥).mono fun p hp ι =>
        X.crBetti_fixed_of_comparison φ p ι hv (hp ι) (hd.of_rat _) (hpp p ι))
  apply IsInvariant.mk hv (hd.of_rat _)
  intro i
  cases i with
  | hod z => exact (H.hodge hx).fixed hv hw (H.filtration X hx v hv hd hpp) z
  | et ℓ σ => exact hf ℓ σ
  | pad p ι =>
      apply minj_gl X.P
      rw [mulVec_mulVec]
      exact hpp p ι

variable [Chevalley]

set_option backward.isDefEq.respectTransparency.types false in
lemma vectorChevalley_et (hx : geo ⊥ X) (ℓ : Nat.Primes) :
    VectorChevalley ((X.sum t).etGroup ℓ) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hy := (H.tens ⊥).sum hx H.tate
  rw [H.etGroup_indep hy ℓ p]
  apply Chevalley.twisted (X.rho p) (t.rho p)
  · obtain ⟨G, hd, he⟩ := H.commonEt _ hy
    rw [← he p] at hd
    exact le_antisymm (zSubgroupClosureOver_minimal
      (Set.range_subset_iff.mpr ((X.sum t).rho_mem_etGroup p))
      ((X.sum t).zClosed_etGroup p) hd)
      (zSubgroupClosure_le_zSubgroupClosureOver _ _)
  · intro e v hv hn hs
    obtain ⟨a, ha⟩ := H.character _ ((H.tens ⊥).eval hy e) v hn hv hs
    simp only [tateTwist_rho, gl_smul_val, smul_mulVec] at ha
    exact ⟨a, ha⟩

variable [CoreHodge]

lemma etGroup_eq (hx : geo ⊥ X) (ℓ) :
    X.etGroup ℓ = X.group := by
  let Y := X.sum t
  have eq : Y.etGroup ℓ = Y.group := by
    refine le_antisymm (Y.etGroup_le_group ℓ) (fun g hg => ?_)
    obtain ⟨e, v, hv, _, he⟩ := H.vectorChevalley_et hx ℓ
    have hy := (H.tens ⊥).eval ((H.tens ⊥).sum hx H.tate) e
    have hi := H.invariant hy ℓ v hv (fun σ => (he _).mp (Y.rho_mem_etGroup ℓ σ))
    have ep := proj_eval_self (Y.eval_generatedBy e) ⟨g, hg⟩
    change _ = e.eval g at ep
    exact (he _).mpr (hi.fixed_group (ep ▸ Subtype.prop _))
  let p : X.GeneratedBy Y := X.generatedBy_sum_left t
  rw [← p.map_etGroup, eq, Subgroup.subgroupOf_self, ← MonoidHom.range_eq_map, p.range_rep]

lemma arithmetic_rat (hx : geo ⊥ X) : X.ArithmeticComparison := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨L, _, _, hL⟩ := (H.etale X hx).exists_kernel p
  obtain ⟨_, A, ha, hart⟩ := H.artin L
  exact arithmeticComparison_of_artin p (H.etale X hx) (H.etGroup_eq hx)
    (fun σ => (hL σ).mpr) (H.etale A ha) hart
    (H.etGroup_eq ((H.tens ⊥).sum hx ha) p)

section
variable {K : IntermediateField ℚ ℂ} [NumberField K] {X : Sys K n}

lemma arithmetic (hx : geo K X) : X.ArithmeticComparison := by
  obtain ⟨_, Y, hy, hs⟩ := H.descend hx
  exact ((H.arithmetic_rat hy).base bot_le (H.weights Y hy).mhs).generatedBy hs.generatedBy

lemma generic (hx : geo K X) : X.Generic :=
  (H.arithmetic hx).generic_of_kernel (fun e => H.kernel K _ ((H.tens K).eval hx e))

end

lemma orbit_le_F (hx : geo ⊥ X) (v) (hv : IsRationalPoint ℚ v)
    (hf : v ∈ X.F RI.hod 0) :
    glOrbitSpan X.group {v} ≤ X.F RI.hod 0 := by
  rw [← (glSub X.P).le_iff_le]
  refine X.dRSub_glOrbitSpan_le.mpr ?_
  rintro g hg _ he
  obtain rfl := he.symm
  let S := X.FdR RI.hod 0
  rw [← H.generic hx] at hg
  refine zClosureOver_minimal ?_
    ((zClosed_vec_subspace S).preimage
      (regular_units_val.matrix_mulVec (regular_const (y := v))))
    ((H.hodge hx).defined_F.preimage ?_) hg
  · exact Set.singleton_subset_iff.mpr ((X.P_mem_dRSub _ v).mpr hf)
  · intro σ _ g
    rw [twist_matrix_mulVec, hv σ (.rat _)]
    rfl

variable [StructureTheory] [FrobeniusDensity]

set_option backward.isDefEq.respectTransparency.types false in
lemma finite (hx : geo ⊥ X) (hh : ∀ z, X.T (.hod z) = 1) :
    Finite X.group := by
  have hw : X.PureWeight RI.hod 0 := fun z => by rw [hh, zpow_zero, one_smul]
  rw [← H.etGroup_eq hx ⟨2, Nat.prime_two⟩]
  apply finite_etGroup_of_integral (H.etale X hx) (H.traceAgreement X hx)
    (H.crPure X hx 0 hw) (H.crIntegral X hx) hh
  rw [H.etGroup_eq hx]
  exact (H.polarizable X hx 0 hw).reductive

lemma fixed_idc (hx : geo ⊥ X) (v) (hv : IsRationalPoint ℚ v)
    (hh : ∀ z, (X.T (.hod z)).val *ᵥ v = v) {g} (hg : g ∈ zIdentityComponent X.group) :
    g.val *ᵥ v = v := by
  obtain ⟨_, Y, f, hf, hi, hr⟩ :=
    (X.isSub_glOrbitSpan (definedOver_singleton_iff.mpr hv)).exists_mono
  let hy := (H.tens ⊥).subquotient hx (.of_mono hf hi)
  have hfin : Finite Y.group := by
    apply H.finite hy
    intro z
    apply Units.ext
    ext i j
    rw [Units.val_one, ← col_apply (Y.T (.hod z)).val j i, ← col_apply (1 : Matrix _ _ ℂ) j i,
      ← mulVec_single_one, ← mulVec_single_one]
    refine congrFun ?_ i
    apply hi
    rw [one_mulVec, mulVec_mulVec, hf.comm, ← mulVec_mulVec, mulVec_single_one]
    have hj : f.col j ∈ glOrbitSpan X.group {v} :=
      hr.le ⟨_, mulVec_single_one f j⟩
    have hh' := mem_hodgePiece_zero_iff.mpr hh
    exact (H.hodge hx).fixed (hf.rat.col j)
      (((H.weights X hx).isSub_W 0).glOrbitSpan_le_iff.mpr
        (Set.singleton_subset_iff.mpr (X.hodgePiece_le_W _ 0 hh')) hj)
      (H.orbit_le_F hx v hv (X.hodgePiece_le_F _ 0 hh') hj) z

  have hb : zIdentityComponent Y.group ≤ ⊥ := by
    apply ZClosed.zIdentityComponent_le
    · rw [Subgroup.coe_bot]
      exact zClosed_singleton
    exact Subgroup.finiteIndex_iff.mp inferInstance
  let p := (Subquotient.of_mono hf hi).generatedBy
  let g' : X.group := ⟨g, zIdentityComponent_le _ hg⟩
  have e : (p.proj g').val = 1 := hb (p.rep_mem_zIdentityComponent g' hg)
  have hc := hf.proj_comm p (.refl X) g'
  rw [e, Units.val_one, Matrix.mul_one, GeneratedBy.proj_refl] at hc
  change f = g.val * f at hc
  obtain ⟨u, hu⟩ := hr.ge (mem_glOrbitSpan X.group {v} (Set.mem_singleton v))
  rw [← hu, mulVecLin_apply, mulVec_mulVec, ← hc]

lemma mt_eq (hx : geo ⊥ X) : X.mt RI.hod = zIdentityComponent X.group := by
  let Y := X.sum t
  have hy : geo ⊥ Y := (H.tens ⊥).sum hx H.tate
  apply (X.generatedBy_sum_left t).mt_eq_of
  refine le_antisymm (H.weights Y hy).mhs.mt_le_zIdentityComponent ?_
  obtain ⟨e, v, hv, _, he⟩ : VectorChevalley (Y.mt RI.hod) :=
    vectorChevalley_mt H.tateAction (fun e => (H.hodge ((H.tens ⊥).eval hy e)).line)
  have ep (g : Y.group) : (Y.eval_generatedBy e).rep g = e.eval g.val :=
    proj_eval_self (Y.eval_generatedBy e) g
  intro g hg
  refine (he g).mpr (H.fixed_idc ((H.tens ⊥).eval hy e) v hv
    (fun z => (he _).mp (Y.T_mem_mt _ z)) ?_)
  exact ep ⟨g, zIdentityComponent_le _ hg⟩ ▸
    (Y.eval_generatedBy e).rep_mem_zIdentityComponent _ hg

lemma comparisonAll : ComparisonAll geo := by
  intro K _ _ _ _ X hx
  obtain ⟨_, Y, hy, hs⟩ := H.descend hx
  exact {
    toArithmeticComparison := H.arithmetic hx
    mhs := (H.weights X hx).mhs
    generic := H.generic hx
    mt_eq := hs.generatedBy.mt_eq_of
      ((H.mt_eq hy).trans ((H.arithmetic_rat hy).component_base bot_le).symm)
  }

end Inputs

public theorem CoreTheorem.assemblyStep
    [CoreHodge] [Chevalley] [StructureTheory] [FrobeniusDensity] :
    CoreTheorem := fun _ _ _ H => H.comparisonAll

end MumfordTate.G
end OAI.NumberTheory.Transcendence
