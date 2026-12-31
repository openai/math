module

public import OAI.NumberTheory.Langlands.SatakeEq.Motion
public import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.NoSmall

/-! # Level factoring -/

public section

open NumberField Topology Filter

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

/-- Arbitrarily small Lie quotient kernels. -/
class SmallKernels (K : Type) [Group K] [TopologicalSpace K] : Prop where
  exists_kernel {U : Set K} : U ∈ 𝓝 (1 : K) → ∃ q : LieQuotient K, (q.kernel : Set K) ⊆ U

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [SmallKernels K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

open SatakeEq

theorem levels_small {U : Set (ZF K ι)} (h : U ∈ 𝓝 (1 : ZF K ι)) :
    ∀ᶠ q in atTop, ((levelMap K ι q).toMonoidHom.ker : Set _) ⊆ U := by
  have hk : (fun k : KF K ι ↦ (1, k)) ⁻¹' U ∈ 𝓝 (1 : KF K ι) :=
    (continuous_const.prodMk continuous_id).continuousAt h
  rw [nhds_subtype_eq_comap] at hk
  obtain ⟨V, hv, hsub⟩ := hk
  obtain ⟨r, hr⟩ := SmallKernels.exists_kernel hv
  filter_upwards [eventually_ge_atTop r] with q hq
  rintro ⟨t, k⟩ htk
  change (t, q.proj (k : K)) = (1, 1) at htk
  obtain ⟨rfl, hk⟩ := Prod.mk.inj htk
  apply hsub (a := k)
  exact hr ((LieQuotient.le_iff.mp hq) ((q.proj_eq_one _).mp hk))

theorem levels_frep {X : FRep ℂ (ZF K ι)} (h : X.IsContinuous) :
    ∀ᶠ q in atTop, (levelMap K ι q).toMonoidHom.ker ≤ X.ρ.ker := by
  obtain ⟨_, hU, e⟩ := h.exists_small
  exact (levels_small hU).mono fun _ hq ↦ e _ hq

theorem _root_.OAI.NumberTheory.Langlands.URep.ρ_eq_one_iff_act {G : Type*} [Group G] [TopologicalSpace G]
    (X : URep G) (g : G) : X.ρ g = 1 ↔ X.act g = 1 := by
  rw [← map_one X.ρ, ← map_one X.act, X.act_apply, X.act_apply,
    Matrix.toEuclideanLin.injective.eq_iff]

theorem levels_urep (X : URep (ZF K ι)) :
    ∀ᶠ q in atTop, ∀ z, levelMap K ι q z = 1 → X.ρ z = 1 :=
  (levels_frep X.isContinuous_rep).mono fun _ h z hz ↦
    (X.ρ_eq_one_iff_act z).mpr (@h z hz)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
