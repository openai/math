module

import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.Langlands.DegreeMap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Resonance
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SmolderAPI.Smolder
public import OAI.NumberTheory.Langlands.Matched
public import OAI.NumberTheory.Langlands.RatComp
public import OAI.NumberTheory.Langlands.FrobAPI
import OAI.NumberTheory.Langlands.FRep.GeoInductionBasic
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.FinPlace.AlmostInertia
import OAI.NumberTheory.Langlands.AbsGal.AbsIndex

/-!
# Fitting geometric blocks for ordinary resonance

Reduce to a finite list of global rational representations by induction;
finite ramification handles almost all primes, and monodromy handles
the high wild tail away from the coefficient prime.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open LieTheory.Langlands
open Filter Topology

variable {ℓ : ℕ} [Fact ℓ.Prime]

section
variable (q : Nat.Primes)

/-- Standard value and coordinate. -/
abbrev pier := FinPlace.ratEquiv.symm q

def ferry : ClosureHom (pier q).Comp ℚ_[q.val] :=
  .of ((pier q).ratCompEquiv q.val).toRingEquiv.toRingHom

lemma ferry_isometry : Isometry (ferry q).base :=
  AddMonoidHomClass.isometry_of_norm _ ((pier q).norm_ratCompEquiv q.val)

lemma ferry_surjective : Function.Surjective (ferry q).base :=
  ((pier q).ratCompEquiv q.val).surjective

end

private def covers (U : Subgroup (AbsGal ℚ)) (q : Nat.Primes) (c : ℕ) : Prop :=
  ∀ α : ClosureHom ℚ ℚ_[q.val], ∀ g ∈ last q c, α.galMap g ∈ U

private lemma covers_of (U : Subgroup (AbsGal ℚ)) [hn : U.Normal]
    {q : Nat.Primes} {c} (α : ClosureHom ℚ ℚ_[q.val])
    (h : ∀ g ∈ last q c, α.galMap g ∈ U) : covers U q c := by
  intro β g hg
  obtain ⟨σ, rfl⟩ := α.exists_auto β (Subsingleton.elim ..)
  rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply]
  exact hn.conj_mem' _ (h g hg) σ

private lemma covers_cofinite (U : Subgroup (AbsGal ℚ)) [U.Normal]
    (h : ∀ᶠ v : FinPlace ℚ in cofinite, ∀ g ∈ AbsGal.inertia v.Comp, v.loc.galMap g ∈ U) :
    ∀ᶠ q in cofinite, covers U q 0 := by
  filter_upwards [FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually h] with q hq
  apply covers_of U ((ferry q).comp (pier q).loc)
  rw [last_zero]
  exact fun g hg => by
    rw [ClosureHom.comp_galMap_apply]
    apply hq
    exact ((ferry q).galMap_mem_inertia (ferry_isometry q).continuous g).mpr hg

private lemma high (q : Nat.Primes) {U : Set (Gp q.val)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ c in atTop, (last q c : Set _) ⊆ U :=
  (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_natCast_atTop_atTop).eventually
    (AbsGal.eventually_upper_subset _ hU)

private lemma high_ker [SmolderAPI] (q : Nat.Primes)
    {X : FRep (QpBar ℓ) (AbsGal ℚ)} (hx : X.IsContinuous) :
    ∀ᶠ c in atTop, q.val ≠ ℓ → covers X.ρ.ker q c := by
  simp only [eventually_all]
  intro hne
  let α : ClosureHom ℚ ℚ_[q.val] := .of (algebraMap ..)
  obtain ⟨t, ht, hm⟩ := SmolderAPI.near _ _ hne
  obtain ⟨N, _, hN⟩ := hm _ (hx.galRes α)
  change {g | (X.galRes α).ρ g.val = endExp (t g • N)} ∈
    𝓝 (⟨1, _⟩ : AbsGal.inertia ℚ_[q.val]) at hN
  rw [nhds_subtype_eq_comap] at hN
  obtain ⟨V, hV, he⟩ := hN
  filter_upwards [high q hV, eventually_gt_atTop 1] with c hc c1
  apply covers_of _ α
  intro g hg
  let i : AbsGal.inertia ℚ_[q.val] := ⟨g, AbsGal.upper_le_inertia _ _ hg⟩
  have hw : i.val ∈ AbsGal.wild ℚ_[q.val] :=
    AbsGal.upper_le_upperPlus _ (sub_pos.mpr (by exact_mod_cast c1)) hg
  have hgi : (X.galRes α).ρ i = endExp (t i • N) := he (show i.val ∈ V from hc hg)
  rw [ht i hw, zero_smul, endExp_zero] at hgi
  exact hgi

lemma refine_open {S : OpenSubgroup (AbsGal ℚ)} (U : OpenSubgroup S) :
    ∃ N : OpenSubgroup (AbsGal ℚ), N.toSubgroup.Normal ∧ N ≤ S ∧
      ∀ g : S, (g : AbsGal ℚ) ∈ N → g ∈ U := by
  have ho := S.isOpen.isOpenMap_subtype_val _ U.isOpen
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho ⟨1, U.one_mem, rfl⟩
  refine ⟨N.toOpenSubgroup, ?_, ?_, ?_⟩
  · infer_instance
  · intro g hg
    obtain ⟨x, _, rfl⟩ := hN hg
    exact x.property
  · intro g hg
    obtain ⟨x, hx, he⟩ := hN hg
    rwa [← Subtype.ext he]

private lemma high_open (q : Nat.Primes) (U : OpenSubgroup (AbsGal ℚ)) [U.toSubgroup.Normal] :
    ∀ᶠ c in atTop, covers U.toSubgroup q c := by
  let α : ClosureHom ℚ ℚ_[q.val] := .of (algebraMap ..)
  have h : α.galMap ⁻¹' (U : Set _) ∈ 𝓝 1 :=
    α.galMap.continuous.continuousAt (U.isOpen.mem_nhds (by change α.galMap 1 ∈ U; rw [map_one]; exact U.one_mem))
  filter_upwards [high q h] with c hc
  exact covers_of _ α (fun _ hg => hc hg)

variable {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

private lemma ker_of_ind (X : FRep (QpBar ℓ) (AbsGal F)) (g : fieldMask e)
    (h : (g : AbsGal ℚ) ∈ (X.galInd e).ρ.ker) : g ∈ (fieldMask.view e X).ρ.ker := by
  let f := e.galMap.toMonoidHom
  have hg : (X.ind f).ρ (f (fieldMask.toAbs e g)) = 1 := by
    change (X.galInd e).ρ (e.galMap _) = _
    rw [fieldMask.galMap_toAbs]
    exact h
  change X.ρ (fieldMask.toAbs e g) = 1
  ext x
  obtain ⟨y, rfl⟩ := X.indEval_surjective (f := f) (e.injective_galMap e.finite) 1 x
  rw [← X.indEval_apply, ← one_mul (f _), ← X.indEval_ρ, hg]
  rfl

namespace ProbeData

variable {ι : QpBar ℓ ≃+* ℂ} (d : ProbeData ι (fieldMask e))
    (X : d.I ⊕ d.J → FRep (QpBar ℓ) (AbsGal F))

private lemma fit (hv : ∀ i, d.V i = fieldMask.view e (X i))
    {U : OpenSubgroup (fieldMask e)} {N : OpenSubgroup (AbsGal ℚ)}
    (hN : N ≤ fieldMask e)
    (hU : ∀ g : fieldMask e, (g : AbsGal ℚ) ∈ N → g ∈ U)
    {q : Nat.Primes} {c} (hc : covers N.toSubgroup q c)
    (h : ∀ i, q.val ≠ ℓ → covers ((X i).galInd e).ρ.ker q c) :
    d.Fit U q c where
  mem α _ hw := hN (hc α _ hw)
  small α _ hw := hU _ (hc α _ hw)
  away hne α _ hw i := by
    rw [hv]
    exact ker_of_ind (X i) _ (h i hne α _ hw)

lemma fittable [SmolderAPI] [IndFrobAPI]
    (hv : ∀ i, d.V i = fieldMask.view e (X i))
    (hfr : ∀ i, (X i).FinitelyRamified) (hct : ∀ i, (X i).IsContinuous) :
    d.Fittable where
  cofinite U := by
    obtain ⟨N, _, hN, hU⟩ := refine_open U
    have h : ∀ᶠ q in cofinite, ∀ i, covers ((X i).galInd e).ρ.ker q 0 := by
      rw [eventually_all]
      exact fun i => covers_cofinite _ ((hfr i).galInd e)
    filter_upwards [covers_cofinite _ (FinPlace.eventually_inertia N), h] with q hc h
    exact d.fit X hv hN hU hc (fun i _ => h i)
  high U q := by
    obtain ⟨N, _, hN, hU⟩ := refine_open U
    have h : ∀ᶠ c in atTop, ∀ i, q.val ≠ ℓ → covers ((X i).galInd e).ρ.ker q c := by
      rw [eventually_all]
      exact fun i => high_ker q (((X i).isContinuous_galInd_iff e e.finite).mpr (hct i))
    filter_upwards [high_open q N, h] with c hc h using d.fit X hv hN hU hc h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData
