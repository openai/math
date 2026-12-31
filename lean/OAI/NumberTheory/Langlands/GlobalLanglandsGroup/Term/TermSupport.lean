module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermArch
public import OAI.NumberTheory.Langlands.BZ.Multisupport
public import OAI.NumberTheory.Langlands.BZ.SupportTheory
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.HilbRep.SmBasic
import OAI.NumberTheory.Langlands.TensorRep
import OAI.NumberTheory.Langlands.TensorTotal
import OAI.Analysis.Langlands.TotalSets
import OAI.NumberTheory.Langlands.TwistBasic
import OAI.NumberTheory.Langlands.SmRep.Conjugate

/-!
# Finite support; assembly

The slice points outwards, with opposite exponent. Pair the conjugate
slice against smooth pure tensors. `BZ.Multisupport` then computes
the support of the dual (by unitarity). Dual back.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Filter _root_.MeasureTheory MGL _root_.Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))} {L : π.ASmooth →ₗ[ℂ] ℂ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)

open HilbRep _root_.NumberField BZ
open scoped InnerProductSpace ComplexConjugate

namespace Packet

open Analysis.Langlands

variable (p : Packet π s) (v : FinPlace F)


abbrev factor (i) := ((p.τ i).loc v).rep

abbrev slot (i) :=
  (p.factor v i).sm.detTwist (LocalChar.normPow _ (p.b i))

def test : MultilinearMap ℂ (fun i => (p.slot v i).V) (p.localOut v) :=
  (tensorPure (p.factor v)).toMultilinearMap.compLinearMap fun i => (p.factor v i).smVal

lemma test_dense : Dense (Submodule.span ℂ (Set.range (p.test v)) : Set (p.localOut v)) :=
  HilbTensor.dense_pure_of_total (fun i => (p.factor v i).smVal) fun i =>
    (p.factor v i).denseRange_smVal.mono Submodule.subset_span

lemma test_act (d x) :
    p.test v (fun i => (p.slot v i).ρ (d i) (x i)) =
      (∏ i, nu (p.b i) (d i)) • (p.localOut v).ρ d (p.test v x) := by
  have e (i) : (p.slot v i).ρ (d i) (x i) =
      nu (p.b i) (d i) • (p.factor v i).sm.ρ (d i) (x i) := by
    rw [← chars_apply (s := s) v.toPlace (fun i => (p.b i : ℂ)) i (d i)]
    rfl
  simp_rw [e]
  rw [MultilinearMap.map_smul_univ]
  congr 1
  change tensorPure _ (fun i => (p.factor v i).smVal _) =
    (tensor _).ρ d (tensorPure _ _)
  rw [ρ_tensorPure]
  simp only [smVal_ρ]

variable (σ : HilbDual (MGL n v.toPlace.Comp))

lemma support_conj [Multisupport v.toPlace.Comp] [HasNonarchAdmissibility]
    (T : σ.rep.sm →ₗ[ℂ] p.localOut v)
    (h : p.Equivariant v (fun g x => σ.rep.sm.ρ g x) T) :
    σ.toIrr.conjugate.support =
      ∑ i, ((((p.τ i).loc v).toIrr.nu (p.b i)).dual).support := by
  let B : σ.rep.sm.conjugate →ₗ[ℂ] MultilinearMap ℂ (fun i => (p.slot v i).V) ℂ :=
    { toFun := fun x => (innerSL ℂ (T (σ.rep.sm.unbar x))).toLinearMap.compMultilinearMap
        (p.test v)
      map_add' := by
        intro x y
        ext w
        simp
      map_smul' := by
        intro c x
        ext w
        simp [map_smulₛₗ] }
  have eq (x w) : B x w = ⟪T (σ.rep.sm.unbar x), p.test v w⟫_ℂ := rfl
  simp_rw [HilbDual.toIrr, Irr.conjugate_ofRep σ.sm_irred, Irr.nu,
    Irr.twist_ofRep (HilbDual.sm_irred _)]
  refine support_of_lower s (p.slot v) σ.sm_irred.conjugate
    (fun i => ((p.τ i).loc v).sm_irred.detTwist _) B ?_ ?_ ?_
  · intro he
    obtain ⟨x, hx⟩ := h.ne
    obtain ⟨y, rfl⟩ := σ.rep.sm.unbar.surjective x
    refine hx (ext_inner_of_total _ (p.test_dense v) fun w => ?_)
    rw [← eq, he, inner_zero_left]
    rfl
  · intro u hu x w
    rw [eq, eq, SmRep.unbar_ρ, h.unip _ hu]
  · intro d x w
    rw [eq, eq, SmRep.unbar_ρ, h.levi, test_act, inner_smul_left, inner_smul_left,
      inner_smul_right, (p.local_unitary v).inner, Complex.conj_ofReal, Complex.ofReal_inv,
      ← mul_assoc (conj _), map_prod, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_one, one_mul]
    intro i _
    have e := Complex.ofReal_cpow (detNorm_pos (d i)).le (-p.b i)
    rw [Complex.ofReal_neg] at e
    rw [nu_apply, ← e, Complex.conj_ofReal, e, ← nu_apply, ← nu_add]
    simp [nu_apply]

variable [HasFlath] [HaveAutoApprox] [HasNonarchAdmissibility]
    {σ' : HilbDual (MGL n (Adele F))}

lemma finite (p : Packet σ'.rep s) (v : FinPlace F)
    [Multisupport v.toPlace.Comp] [SupportTheory v.toPlace.Comp] :
    (σ'.loc v).toIrr.support =
      ∑ i, (((p.τ i).loc v).toIrr.nu (p.b i)).support := by
  obtain ⟨T, h⟩ := p.local_finite v
  have he := p.support_conj v (σ'.loc v) T h
  rw [← (σ'.loc v).toIrr_dual_eq_conjugate, HilbDual.toIrr_dual] at he
  let D : Multiset (Letter v.toPlace.Comp) →+ _ :=
    ⟨⟨Multiset.map Letter.dual, rfl⟩, Multiset.map_add _⟩
  have k (x : Irr v.toPlace.Comp) : D x.dual.support = x.support :=
    (x.dual.support_dual).symm.trans (by rw [x.dual_dual])
  simpa only [map_sum, k] using congrArg D he

public lemma support [HasArchAdjunction]
    (p : Packet σ'.rep s) (multi : AllMultisupport) (supp : AllSupportTheory)
    (hs : ∀ i, 0 < s.size i) : Nonempty (CuspSupport σ') := by
  let D : CuspBlocks F n := { ι, s, pos := hs, τ := p.τ, b := p.b }
  choose T hT eT using p.arch
  refine ⟨⟨D, fun v => ?_, T, hT, eT⟩⟩
  have := multi v.toPlace.Comp
  have := supp v.toPlace.Comp
  exact p.finite v

end Packet

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
