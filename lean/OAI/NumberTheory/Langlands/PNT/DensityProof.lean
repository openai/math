module

public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
import OAI.NumberTheory.Langlands.FinPlace.FrobProjection

/-!
# Frobenius density from Chebotarev
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open scoped Classical
open FinPlace Module
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [Algebra L (AlgClosure K)] [IsScalarTower K L (AlgClosure K)]

private lemma hit {U : Set (AbsGal K)} (σ : Gal(L/K))
    (h : ∀ t : AbsGal K, AlgEquiv.restrictNormalHom L t = σ → t ∈ U)
    (v : FinPlace K) (hu : v.Unram L) (hne : elementWeight σ v ≠ 0) :
    Hits U v := by
  obtain ⟨u,huv,rfl⟩ : ∃ u : FinPlace L, u.restrict (algebraMap K L) = v ∧ u.arFrob K = σ := by
    contrapose! hne
    rw [elementWeight, Finset.sum_eq_zero, zero_div]
    exact fun u huv => ite_eq_right (hne u ((mem_over ..).mp huv))
  let i := v.loc.bar.comp (algebraMap L (AlgClosure K))
  obtain ⟨w,hw⟩ := exists_induces v.loc.base v.toPlace.denseRange i (fun x => by
    rw [show i = _ from rfl, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, v.loc.commutes])
  have hwv : w.restrict (algebraMap K L) = v :=
    Place.finite.inj (Place.ext fun x =>
      (hw.norm_base x).symm.trans (v.toPlace.norm_algebraMap x))
  obtain ⟨g,hg⟩ := isConj_iff.mp (isConj_arFrob (hwv.trans huv.symm))
  obtain ⟨a,ha⟩ := AlgEquiv.restrictNormalHom_surjective (AlgClosure K) g
  refine ⟨a, fun τ hτ => h _ ?_⟩
  have eq : AlgEquiv.restrictNormalHom L (v.loc.galMap τ) = w.arFrob K := by
    refine arFrob_unique (hu w hwv) (hw.isArithFrobAt (fun y => ?_) hτ)
    exact (v.loc.bar_galMap τ _).symm.trans
      (congrArg v.loc.bar ((v.loc.galMap τ).restrictNormal_commutes L y).symm)
  rw [map_mul, map_mul, map_inv, eq, ha, hg]

private lemma target_of [Chebotarev] {U : Set (AbsGal K)} (σ : Gal(L/K))
    (sub : ∀ t : AbsGal K, AlgEquiv.restrictNormalHom L t = σ → t ∈ U) :
    ∃ (w : FinPlace K → ℝ) (d : ℝ), 0 < d ∧ HasPNT (ideals K) w d ∧
      (∀ v, 0 ≤ w v) ∧ (∀ v, w v ≤ 1) ∧ ∀ v, w v ≠ 0 → v.q = v.p.val ∧ Hits U v := by
  let w (v : FinPlace K) :=
    if v.q = v.p.val ∧ v.Unram L then elementWeight σ v else 0
  have m : ElementModel ∅ σ w :=
    ⟨fun _ => ite_nonneg (elementWeight_nonneg ..) le_rfl,
      fun _ => by unfold w; split; exact elementWeight_le_one ..; exact zero_le_one,
      fun _ h h' _ => ite_eq_left ⟨h,h'⟩⟩
  refine ⟨w, (finrank K L : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr finrank_pos),
    Chebotarev.standard.model m, m.nonneg, m.le_one, ?_⟩
  intro v hv
  have e : v.q = v.p.val ∧ v.Unram L := by_contra fun h => hv (ite_eq_right h)
  have eq : w v = elementWeight σ v := ite_eq_left e
  exact ⟨e.1, hit σ sub v e.2 (eq ▸ hv)⟩

theorem density_of [Chebotarev] : FrobeniusDensity where
  target {F} _ _ {U} ho hne := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨E,hfd,hn,hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgClosure F)
      ((x * ·) ⁻¹' U)).mp ((ho.preimage (continuous_const.mul continuous_id)).mem_nhds
      (by simpa))
    have : NumberField E := .of_module_finite F E
    have : IsGalois F E := {}
    let σ := AlgEquiv.restrictNormalHom E x
    have sub (t : AbsGal F) (ht : AlgEquiv.restrictNormalHom E t = σ) : t ∈ U := by
      rw [← mul_inv_cancel_left x t]
      apply hE
      rw [← E.restrictNormalHom_ker, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, ht]
      exact inv_mul_cancel _
    exact target_of σ sub

end OAI.NumberTheory.Langlands.PNT
