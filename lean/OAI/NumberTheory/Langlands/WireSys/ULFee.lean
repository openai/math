module

public import OAI.NumberTheory.Langlands.WireSys.TariffAttain
import OAI.NumberTheory.Langlands.WireSys.AttainedBasic
import OAI.NumberTheory.Langlands.UFrame.Saturation
public import OAI.NumberTheory.Langlands.WireSys.UL

/-!
# Fees on an ultraproduct
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.UL

open Optimization.Langlands
open Filter Topology

variable {C : Ac} [Tensor C] {I : Type*} {U : UFrame I} {S : I → WireSys C} {T : WireSys C}
  (Q : UL U S T)

theorem exists_fees (F : ∀ i, (S i).Fees) :
    ∃ D : T.Fees, ∀ {X} (x : ∀ i, (S i).pred X),
      Tendsto (fun i ↦ (F i).fee (x i)) U.f (𝓝 (D.fee (Q.cls x))) := by
  have hex (X) (y : T.pred X) :
      ∃ r, ∀ x, Q.cls x = y → Tendsto (fun i ↦ (F i).fee (x i)) U.f (𝓝 r) := by
    obtain ⟨x,rfl⟩ := Q.surj y
    obtain ⟨b,hb⟩ := Q.bdd X
    let f i := (F i).fee (x i)
    have h : Set.Icc 0 b ∈ U.ultra.map f :=
      hb.mono fun i hi ↦ ⟨(F i).fee.nonneg _, ((F i).le_mass _).trans hi⟩
    obtain ⟨r, -, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (U.ultra.map f)
      (le_principal_iff.mpr h)
    refine ⟨r, fun z hz ↦ (show Tendsto f U.f (𝓝 r) from hr).congr_dist ?_⟩
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) (Q.eq_iff.mp hz.symm)
    rw [Real.dist_eq, dist_eq_rdist]
    exact (F i).fee.abs_sub_le ..
  choose d hd using hex
  have hc {X} (x : ∀ i, (S i).pred X) := hd X _ x rfl
  let fee X : Fee (T.pred X) := {
    toFun := d X
    nonneg p := by
      obtain ⟨x,rfl⟩ := Q.surj p
      exact ge_of_tendsto' (hc x) (fun i ↦ (F i).fee.nonneg _)
    submod p q := by
      obtain ⟨x,rfl⟩ := Q.surj p
      obtain ⟨y,rfl⟩ := Q.surj q
      rw [← Q.cls_sup, ← Q.cls_inf]
      exact le_of_tendsto_of_tendsto' ((hc _).add (hc _)) ((hc x).add (hc y))
        (fun i ↦ (F i).fee.submod ..)
    lip p q := by
      obtain ⟨x,rfl⟩ := Q.surj p
      obtain ⟨y,rfl⟩ := Q.surj q
      rw [← dist_eq_rdist]
      refine le_of_tendsto_of_tendsto' (hc x) ((hc y).add (Q.tendsto_dist x y))
        (fun i ↦ ?_)
      rw [dist_eq_rdist]
      exact (F i).fee.lip ..
    bot := tendsto_nhds_unique (hd _ _ _ Q.cls_bot) (by simp)
    top := tendsto_nhds_unique (hd _ _ _ Q.cls_top) (by simp)
  }
  exact ⟨{
    fee := fee _
    map_le f p := by
      obtain ⟨x,rfl⟩ := Q.surj p
      rw [← Q.cls_map]
      exact le_of_tendsto_of_tendsto' (hc _) (hc _) (fun i ↦ (F i).map_le ..)
    pre_le f p := by
      obtain ⟨x,rfl⟩ := Q.surj p
      rw [← Q.cls_pre]
      exact le_of_tendsto_of_tendsto' (hc _) (hc _) (fun i ↦ (F i).pre_le ..)
    cyl Y _ p := by
      obtain ⟨x,rfl⟩ := Q.surj p
      rw [← Q.cls_cyl]
      exact tendsto_nhds_unique (hc _)
        (((hc x).mul (Q.tendsto_mass Y)).congr (fun i ↦ Eq.symm ((F i).cyl ..)))
    }, hc⟩

end OAI.NumberTheory.Langlands.WireSys.UL

namespace OAI.NumberTheory.Langlands.WireSys

open Filter Topology

variable {C : Ac} [Tensor C] {I : Type*} {U : UFrame I} [U.CI]
  {S T : WireSys C}

theorem Tariff.tight_iff (P : S.Tariff) {X : I → C} (x : ∀ i, S.pred (X i)) :
    P.Tight U.f x ↔ ∀ b : I → ℝ, Tendsto b U.f atTop →
      Tendsto (fun i ↦ (P.fees (b i)).fee (x i)) U.f (𝓝 0) := by
  refine ⟨fun h _ ↦ h.tendsto, fun h ε hε ↦ ?_⟩
  by_contra hh
  have hn (n : ℕ) : ∀ᶠ i in U.f, ¬ (P.fees n).fee (x i) ≤ ε :=
    Ultrafilter.eventually_not.mpr (fun e ↦ hh ⟨_,e⟩)
  obtain ⟨f,hf,hb⟩ := U.diagonal hn
  obtain ⟨i,hi,he⟩ := (hb.and
    ((h _ (tendsto_natCast_atTop_atTop.comp hf)).eventually_le_const hε)).exists
  exact hi _ le_rfl he

theorem UL.exists_tight (Q : UL U (fun _ ↦ S) T) (P : S.Tariff) :
    ∃ V : T.Sub, V.AttainClosed ∧ ∀ {X} (x : I → S.pred X), V.mem (Q.cls x) ↔ P.Tight U.f x := by
  choose F hF using fun b : I → ℝ ↦ Q.exists_fees (fun i ↦ P.fees (b i))
  refine ⟨⨅ b, ⨅ _ : Tendsto b U.f atTop, (F b).clear, Sub.attainClosed_iInf
    (fun _ ↦ Sub.attainClosed_iInf (fun _ ↦ Fees.attainClosed_clear _)), ?_⟩
  intro X x
  simp only [Sub.mem_iInf, Fees.mem_clear, P.tight_iff]
  exact forall_congr' fun b ↦ forall_congr' fun _ ↦
    ⟨fun h ↦ by rw [← h]; exact hF b x,
      fun h ↦ tendsto_nhds_unique (hF b x) h⟩

end OAI.NumberTheory.Langlands.WireSys
