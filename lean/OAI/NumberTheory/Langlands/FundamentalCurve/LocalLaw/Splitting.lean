module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteCoordinates
import OAI.NumberTheory.Langlands.TimeGroup.Central
import OAI.NumberTheory.Langlands.LieCompact
import OAI.NumberTheory.Langlands.PeterWeyl
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Splitting a phase line
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Langlands

open Set Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable (t : G →ₜ* Multiplicative ℝ) (prop : IsProperMap t)

/- The central period generates a cocompact closed subgroup. -/
include prop in
lemma period_quot (a : G) [(Subgroup.zpowers a).Normal] (ha : 0 < (t a).toAdd) :
    IsClosed (Subgroup.zpowers a : Set G) ∧ CompactSpace (G ⧸ Subgroup.zpowers a) ∧
    (∀ x ∈ Subgroup.zpowers a, (t x).toAdd = 0 → x = 1) := by
  let V := Ioo (-(t a).toAdd) (t a).toAdd
  have v : (0 : ℝ) ∈ V := ⟨neg_neg_of_pos ha,ha⟩
  have small : ∀ x ∈ Subgroup.zpowers a, (t x).toAdd ∈ V → x = 1 := by
    rintro _ ⟨n,rfl⟩ h
    simp only [V,map_zpow,toAdd_zpow,zsmul_eq_mul, mem_Ioo] at h
    have h₁ : (-1:ℝ) < n := (mul_lt_mul_iff_left₀ ha).mp (by simpa using h.1)
    have h₂ : (n:ℝ) < 1 := (mul_lt_mul_iff_left₀ ha).mp (by simpa using h.2)
    norm_cast at h₁ h₂
    simp [show n = 0 by omega]
  refine ⟨?_,?_,fun x hx e => small x hx (by rwa [e])⟩
  · have : DiscreteTopology (Subgroup.zpowers a) := by
      apply discreteTopology_of_isOpen_singleton_one
      have e : ({1} : Set (Subgroup.zpowers a)) = (fun x : Subgroup.zpowers a => (t x).toAdd) ⁻¹' V := by
        ext x
        exact ⟨by rintro (rfl : x = 1); simpa using v, fun h => Subtype.ext (small _ x.2 h)⟩
      rw [e]
      exact isOpen_Ioo.preimage (t.continuous.toAdd.comp continuous_subtype_val)
    exact Subgroup.isClosed_of_discreteTopology
  · let K := (fun x => (t x).toAdd) ⁻¹' Icc 0 (0 + (t a).toAdd)
    let q := QuotientGroup.mk' (Subgroup.zpowers a)
    have ck : IsCompact K := prop.isCompact_preimage (show IsCompact (Icc (0:ℝ) _) from isCompact_Icc)
    have e : q '' K = univ := by
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ y
      obtain ⟨n,h,-⟩ := existsUnique_sub_zsmul_mem_Ico ha (t x).toAdd 0
      have qa : q a = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
      exact ⟨x / a ^ n, by simpa [K] using Ico_subset_Icc_self h,
        show q _ = q x by simp [qa]⟩
    exact ⟨e ▸ ck.image (show Continuous q from QuotientGroup.continuous_mk)⟩

lemma separates [CompactSpace G] (S : Set G) (hs : IsClosed S) (one : 1 ∉ S) :
    ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K) (_ : IsCompactLie K)
      (q : G →ₜ* K), ∀ x ∈ S, q x ≠ 1 := by
  obtain ⟨X,h⟩ := urep_separate hs one
  let U := unitary (Matrix (Fin X.dim) (Fin X.dim) ℂ)
  let r : G →* U := X.ρ.codRestrict U X.unitary
  have c : Continuous r := X.continuous_ρ.subtype_mk _
  have : CompactSpace r.range := isCompact_iff_compactSpace.mp (isCompact_range c)
  have : IsMatrixLie r.range := IsMatrixLie.of_embedding (U.subtype.comp r.range.subtype)
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  refine ⟨_,inferInstance,inferInstance,IsLie.isCompactLie _,⟨r.rangeRestrict,c.subtype_mk _⟩,
    fun x hx e => h x hx ?_⟩
  rw [map_one]
  exact (congrArg (fun y : r.range => y.val.val) e).symm

variable (sur : Function.Surjective t)
include prop sur

lemma split (period : ∃ a ∈ Subgroup.center G, 0 < (t a).toAdd)
    (det : DetectsNormals (fun x => (t x).toAdd)) :
    Nonempty (PhaseLine (fun x => (t x).toAdd)) := by
  obtain ⟨B,cb,one,tb,detect⟩ := det
  obtain ⟨a,ha,pos⟩ := period
  let N := Subgroup.zpowers a
  have : N.Normal := ⟨fun x hx y => by
    rw [Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr ha hx), mul_inv_cancel_right]
    exact hx⟩
  obtain ⟨closed,compact,small⟩ := period_quot t prop a pos
  let q : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  have miss : 1 ∉ q '' B := by
    rintro ⟨x,hx,h⟩
    exact one (small x ((QuotientGroup.eq_one_iff _).mp h) (tb x hx) ▸ hx)
  obtain ⟨K,_,_,_,r,hr⟩ := separates _ (cb.image q.continuous).isClosed miss
  let f : G →* TimeGroup K := t.toMonoidHom.prod (r.comp q).toMonoidHom
  have p : IsProperMap f := isProperMap_of_comp_of_t2
    (t.continuous.prodMk (r.comp q).continuous) continuous_fst prop
  have i : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (detect f.ker inferInstance
    (fun x hx => congrArg (fun y => y.1.toAdd) (show f x = 1 from hx))
    (fun x hx xb => hr _ ⟨_,xb,rfl⟩ (congrArg Prod.snd (show f x = 1 from hx))))
  have emb : IsClosedEmbedding f :=
    IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨p.continuous,i,p.isClosedMap⟩
  let D : ClosedSubgroup (TimeGroup K) := ⟨f.range,p.isClosed_range⟩
  have s : Function.Surjective (TimeGroup.tau D) := by
    intro t
    obtain ⟨x,hx⟩ := sur (.ofAdd t)
    exact ⟨⟨f x, x,rfl⟩,hx⟩
  obtain ⟨c,cc,m,tc,z⟩ := TimeGroup.exists_center_line D s
  choose d hd using show ∀ t, ∃ x, f x = (c t).val from fun t => (c t).property
  refine ⟨⟨d,?_,fun t u => i ?_,fun t => ?_,fun t => Subgroup.mem_center_iff.mpr
    (fun x => i ?_)⟩⟩
  · apply emb.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def,hd]
    exact continuous_subtype_val.comp cc
  · rw [map_mul,hd,hd,hd,m]; rfl
  · exact (congrArg (fun y => y.1.toAdd) (hd t)).trans (tc t)
  · rw [map_mul,map_mul,hd]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp (z t) ⟨f x, x,rfl⟩)

omit prop sur

public theorem splittingResult : SplittingResult where
  split t h p s := split ⟨MonoidHom.mk' (fun x => Multiplicative.ofAdd (t x)) h,p.continuous⟩ p s
  quotient _ _ _ := inferInstance

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
