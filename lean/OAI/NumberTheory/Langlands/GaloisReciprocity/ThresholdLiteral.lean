module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Threshold
public import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.URep.Pullback
import OAI.NumberTheory.Langlands.FactorRep
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
Literal version of Threshold as a height bound for unitary matrix
representations, assuming bounded angular weights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup _root_.NumberField ArchBlock

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [HasLoc K]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)

def polar (σ : F →+* ℂ) : ℂˣ →ₜ* ZF K e :=
  (locInf K e (InfinitePlace.mk σ)).comp (Param.complexIn (archExtension σ))

variable {K e} (X : URep (ZF K e)) (σ : F →+* ℂ) {a : ℤ × ℂ}

private lemma rhoWeight (a : ℤ × ℂ) (z : ℂˣ) :
    (weightParam a).rep.ρ z = weightChar a z • (1 : Module.End ℂ _) := by
  let L := (weightParam a).rep
  have hd : L.dim = 1 := by simp [L]
  have hc : weightChar a z = L.det z := by
    rw [← char_weightParam, ← Param.char_rep]
    change L.char z = _
    rw [FRep.char, FRep.ρ_of_dim_one hd, map_smul, LinearMap.trace_id, ← FRep.dim, hd]
    simp
  rw [hc, FRep.ρ_of_dim_one hd]
  rfl

private lemma eigen (h : a ∈ X.toParam.archWeights σ) :
    ∃ x : X.Space, x ≠ 0 ∧ ∀ z, X.act (polar K e σ z) x = weightChar a z • x := by
  let Y := X.comp (polar K e σ)
  have hy : weightParam a ≤ Y.toParam :=
    (Param.mem_weights ..).mp h
  obtain ⟨f, hf⟩ := ((Param.embeds_rep_iff ..).mpr hy).trans Y.rep_toParam.embeds
  let L := (weightParam a).rep
  have hd : L.dim = 1 := by simp [L]
  have ht : Nontrivial L := Module.nontrivial_of_finrank_pos (by rw [← FRep.dim, hd]; simp)
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  refine ⟨f x, fun hh => hx (hf (hh.trans (map_zero f).symm)), fun z => ?_⟩
  change Y.rep.ρ z (f x) = _ • f x
  rw [← f.comm, rhoWeight]
  exact map_smul _ _ _

/-- Occurrence of an angular weight. -/
def AngularWeight (j : ℤ) : Prop :=
  ∃ x : X.Space, x ≠ 0 ∧ ∀ z : ℂˣ, ‖z.val‖ = 1 →
    X.act (polar K e σ z) x = z.val ^ j • x

/-- Trivial on the positive reals and -1. -/
def KillsReal : Prop :=
  ∀ z : ℂˣ, (∃ r : ℝ, z.val = (r : ℂ)) → X.act (polar K e σ z) = 1

lemma AngularWeight.even {j : ℤ} (h : AngularWeight X σ j) (hR : KillsReal X σ) :
    Even j := by
  obtain ⟨x, hx, he⟩ := h
  have hm := he (-1) (by simp)
  rw [hR _ ⟨-1, by simp⟩] at hm
  by_contra ho
  have hh : (1 : ℂ) = (-1) ^ j := smul_left_injective ℂ hx (by simpa using hm)
  rw [(Int.not_even_iff_odd.mp ho).neg_one_zpow] at hh
  norm_num at hh

private lemma radial (hR : KillsReal X σ) (h : a ∈ X.toParam.archWeights σ) : a.2 = 0 := by
  obtain ⟨x, hx, he⟩ := eigen X σ h
  suffices a = (a.1, 0) by exact congrArg Prod.snd this
  apply weightParam_injective
  ext z
  let r := ‖z.val‖
  have hr : 0 < r := norm_pos_iff.mpr z.ne_zero
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let u := Units.mk0 (r : ℂ) hr'
  have hu : ‖u.val‖ = r := by simp [u, abs_of_pos hr]
  have e := he u
  rw [hR _ ⟨r, rfl⟩] at e
  have hh : weightChar a u = 1 := smul_left_injective ℂ hx (by simpa using e.symm)
  rw [weightChar, hu, show u.val = _ from Eq.refl (r : ℂ), div_self hr', one_zpow, one_mul] at hh
  rw [char_weightParam, char_weightParam, weightChar, weightChar, hh]
  simp

lemma angularWeight_iff {j : ℤ} (hR : KillsReal X σ) :
    AngularWeight X σ j ↔ j ∈ (X.toParam.archWeights σ).map Prod.fst := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, he⟩
    have act (z : ℂˣ) :
        X.act (polar K e σ z) x = weightChar (j, 0) z • x := by
      let r := ‖z.val‖
      have hr : 0 < r := norm_pos_iff.mpr z.ne_zero
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      let u := Units.mk0 (r : ℂ) hr'
      have hu : ‖u.val‖ = r := by simp [u, abs_of_pos hr]
      have hh := he (z / u) (by rw [Units.val_div_eq_div_val, norm_div, hu, div_self hr.ne'])
      rw [div_eq_mul_inv, map_mul, map_mul, hR u⁻¹ ⟨r⁻¹, by simp [u]⟩, mul_one] at hh
      simpa [weightChar, u, r, div_eq_mul_inv] using hh
    refine Multiset.mem_map.mpr ⟨(j, 0), ?_, rfl⟩
    let Y := X.comp (polar K e σ)
    suffices weightParam (j, 0) ≤ Y.toParam from (Param.mem_weights ..).mpr this
    apply (Param.embeds_rep_iff ..).mp
    refine FRep.Embeds.trans ?_ Y.rep_toParam.symm.embeds
    let L := (weightParam (j, 0)).rep
    let el : L ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (by rw [← FRep.dim]; simp [L])
    let f : L →ₗ[ℂ] Y.rep := LinearMap.smulRight el.toLinearMap x
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro z
      ext l
      rw [LinearMap.comp_apply, rhoWeight, LinearMap.smul_apply, map_smul]
      change weightChar (j, 0) z • (el l • x) = X.act (polar K e σ z) (el l • x)
      rw [map_smul, act, smul_comm]
    · exact fun _ _ h => el.injective (smul_left_injective ℂ hx h)
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp h
    obtain ⟨x, hx, he⟩ := eigen X σ ha
    exact ⟨x, hx, fun z hz => by simpa [weightChar, hz] using he z⟩

lemma angleBound (hR : KillsReal X σ) (hd : 0 < X.dim) :
    ∃ j : ℤ, AngularWeight X σ j ∧ ∀ i, AngularWeight X σ i → |i| ≤ |j| := by
  classical
  let M := (X.toParam.archWeights σ).map Prod.fst
  have h : M.card = X.dim := by simp [M, Param.archWeights, archWeightsOf]
  have hn : M.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    exact Multiset.card_pos.mp (h.symm ▸ hd)
  simpa [angularWeight_iff X σ hR, M] using Finset.exists_max_image _ abs hn

variable [Stabilizers K]

theorem Threshold.literal (h : Threshold K) (d : ℕ)
    (hR : ∀ σ, KillsReal X σ)
    (hb : ∀ σ m, AngularWeight X σ (2*m) → |m| ≤ d) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
      ∀ v, goodAt K e v {k | X.act (1, k) = 1} →
      ∀ z ∈ frobs K e v,
        (∀ j : ℤ, X.char (z ^ j) ∈ E) ∧
        ∀ x ∈ (X.act z).charpoly.roots,
          IsIntegral ℤ ((v.q : ℂ)^d * x) ∧
          weilHeight x ≤ 2*d*Real.log v.q := by
  have main : ∀ σ, ∀ a ∈ X.toParam.archWeights σ, ∃ m : ℤ, |m| ≤ d ∧ a = (2*m, 0) := by
    intro σ a ha
    obtain ⟨x, hx, he⟩ := eigen X σ ha
    have hj : AngularWeight X σ a.1 :=
      ⟨x, hx, fun z hz => by simpa [weightChar, hz] using he z⟩
    obtain ⟨m, hm⟩ := hj.even _ _ (hR σ)
    rw [← two_mul] at hm
    exact ⟨m, hb _ _ (hm ▸ hj), Prod.ext hm (radial X σ (hR σ) ha)⟩
  obtain ⟨E, hf, hh⟩ := h F e X.toParam d X.unitary_toParam main
  · refine ⟨E, hf, fun v hv z hz => ?_⟩
    have hg : X.toParam.GoodAt v := by
      intro x hx k hk
      change (1, k) ∈ X.toParam.ker
      rw [Param.ker_eq_of_iso _ _ X.rep_toParam]
      exact hv x hx k hk
    have q := hh v hg z hz
    rw [URep.char_toParam] at q
    change _ ∧ ∀ x ∈ X.toParam.rep.roots z, _ at q
    rw [X.rep_toParam.roots] at q
    exact q

end OAI.NumberTheory.Langlands.GaloisReciprocity
