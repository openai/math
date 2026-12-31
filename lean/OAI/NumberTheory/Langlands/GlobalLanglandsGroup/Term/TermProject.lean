module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermForm
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermGram
import OAI.NumberTheory.Langlands.FastGL
import OAI.NumberTheory.Langlands.UCusp.Operations
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.RealizationBasic
import OAI.NumberTheory.Langlands.HilbRep.SemiTopology
import OAI.NumberTheory.Langlands.HilbRep.TensorOps
import OAI.NumberTheory.Langlands.TensorRep

/-!
# Construction of the packet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Langlands

open Filter _root_.MeasureTheory Langlands.MGL Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))} {L : π.ASmooth →ₗ[ℂ] ℂ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)
local notation "B" i:max => MGL (s.size i) (Adele F)

local notation "μ" => Measure.pi (fun i => autoMeasure (s.size i) F)

open Langlands.HilbRep
open scoped InnerProductSpace


/-- Absorb imaginary parts of the exponents. -/
lemma packet_of_complex (τ : ∀ i, UCusp F (s.size i))
    (T : π.ASmooth →ₗ[ℂ] tensor (fun i => (τ i).rep)) (z : ι → ℂ)
    (hn : T ≠ 0)
    (hc : ∀ m, 0 < m → Continuous (fun v : π.aLevel m => T v))
    (hu : ∀ u ∈ s.lowerUnipotent (Adele F), ∀ v, T (π.aρ u v) = T v)
    (hg : ∀ g v, T (π.aρ (s.block g) v) = (∏ i, nu (z i) (g i)) •
      (tensor (fun i => (τ i).rep)).ρ g (T v)) :
    Nonempty (Packet π s) := by
  let c i := (z i).re
  let w i := z i - c i
  let χ i := HeckeChar.normPow F (w i)
  have unit i : (χ i).IsUnitary := fun x => by simp [χ, HeckeChar.norm_normPow, w, c]
  let τ' i := (τ i).twist (χ i) (unit i)
  let ψ i := (χ i).comp (classDet (s.size i) F)
  have val i g : (ψ i g : ℂ) = nu (w i) g := by
    dsimp [ψ, χ]
    have h := detNorm_pos g
    rw [nu_apply, HeckeChar.coe_normPow, Complex.cpow_def_of_ne_zero (by exact_mod_cast h.ne'),
      ← Complex.ofReal_log h.le, mul_comm, classDet_apply, IdeleClass.modulus_mk]
    rfl
  obtain ⟨e, he⟩ := (isIso_tensor (fun i => (τ' i).rep)
    (fun i => (τ i).rep.twist (ψ i)) fun i => (τ i).rep_twist ..).symm
  refine ⟨⟨τ', c, e.toLinearEquiv.toLinearMap.comp T, ?_, ?_, ?_, ?_⟩⟩
  · intro h
    apply hn
    apply LinearMap.ext
    intro v
    exact e.injective ((DFunLike.congr_fun h v).trans (map_zero e).symm)
  · intro m hm
    exact e.continuous.comp (hc m hm)
  · intro u h v
    exact congrArg e (hu u h v)
  · intro g v
    change e (T _) = _ • (tensor _).ρ _ (e (T v))
    rw [← he, tensor_twist_ρ, smul_apply, ← map_smul, smul_smul,
      ← Finset.prod_mul_distrib, hg]
    simp_rw [val, ← nu_add, show ∀ i, c i + w i = z i by intro; dsimp [w]; abel]


variable [NeZero n] [HaveAutoGrowth] [HaveArchDecay F] [HaveAutoApprox]
  [HasFiniteVolume] [HaveCuspDecomp] [CuspDecay] [HaveUnipotentDHaar F]

open scoped Langlands.FastGL in
lemma packet (hu : π.Unitary) (hs : ∀ i, 0 < s.size i) {z : ι → ℂ}
    (hL : Invariant π s L) (hn : L ≠ 0) (hc : Cuspidal π s L) (hz : Exponents π s L z) :
    Nonempty (Packet π s) := by
  have nz (i) : NeZero (s.size i) := ⟨(hs i).ne'⟩
  have good v : Good (form s L v) := by
    obtain ⟨m, hm, hv⟩ := π.exists_level v
    let w : π.aLevel m := ⟨v, hv⟩
    obtain ⟨C, hC, b⟩ := form_bound hu hs hL hc hm _ (isCompact_singleton (x := w))
    refine ⟨⟨?_, C, hC.le, b w rfl⟩, fun i x => form_rat hL v x i,
      fun i x => form_split v x i⟩
    simpa only [Function.comp_def, id_eq, w] using
      (form_cont hL hm).comp ((continuous_const (y := w)).prodMk continuous_id)
  have mem v : MemLp (form s L v) 2 μ := nice_memLp (good v).toNice
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! he; exact hn (LinearMap.ext he)
  obtain ⟨t, w, hw⟩ := (good v).test (fun i x => form_cusp hc v x i)
    (show form s L v 1 ≠ 0 by simpa [form_one])
  obtain ⟨P, hP⟩ := Test.exists_projector t
  let T := P.toLinearMap.comp (liftL2 (form s L) mem)
  refine packet_of_complex (fun i => (t i).cusp) T z ?_ ?_ ?_ ?_
  · intro h
    have : ⟪Test.vec t w, T v⟫_ℂ ≠ 0 := (hP _ (mem v) w).trans_ne hw
    exact this (by rw [h, LinearMap.zero_apply, inner_zero_right])
  · intro m hm
    suffices c : Continuous (fun a : π.aLevel m => liftL2 (form s L) mem a) by
      simpa only [Function.comp_def, T, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe] using P.continuous.comp c
    have : FirstCountableTopology π.ASmooth :=
      (IsInducing.subtypeVal (t := (π.aSub : Set π.arch.Smooth))).firstCountableTopology
    have : FirstCountableTopology (π.aLevel m) :=
      (IsInducing.subtypeVal (t := (π.aLevel m : Set π.ASmooth))).firstCountableTopology
    exact continuous_liftL2 ((form s L).comp (π.aLevel m).subtype) (fun a => mem a)
      (fun x => by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype]
        simpa only [Function.comp_def, id_eq] using
          (form_cont hL hm).comp (continuous_id.prodMk (continuous_const (y := x))))
      (form_bound hu hs hL hc hm)
  · intro u h a
    change P ((mem _).toLp _) = P ((mem _).toLp _)
    simp only [form_unip hL h]
  · exact fun g a => hP.equiv (good a) (mem a) (mem _) g _ (form_equiv hz a g)

lemma haveProject (σ : HilbDual G) : Project σ := by
  intro _ _ _ s hs L z
  exact packet σ.unitary hs

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
