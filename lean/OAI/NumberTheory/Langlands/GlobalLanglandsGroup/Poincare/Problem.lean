module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.TransferGL
import OAI.NumberTheory.Langlands.MGL.Topology
import OAI.NumberTheory.Langlands.HeckeCharacterProduct

/-!
# Adelically transferring from prescribed finite locales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open Langlands

open Set _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {T : Finset (FinPlace F)}

lemma continuous_poolProj :
    Continuous (poolProj T (n := n)) :=
  continuous_pi fun _ ↦ MGL.continuous_eval _

/-- Spherical condition at all finite places other than `T`. -/
def sphericalK (n : ℕ) (T : Finset (FinPlace F)) : Subgroup (MGL n (Adele F)) :=
  MGL.adelK n F ⊓ ((poolProj T).ker ⊓ MGL.arch.ker)

lemma compact_sphericalK : IsCompact (sphericalK n T : Set (MGL n (Adele F))) := by
  have h : Continuous (MGL.arch (n := n) (F := F)) :=
    continuous_pi fun _ ↦ MGL.continuous_eval _
  exact (MGL.isCompact_adelK n F).inter_right
    ((isClosed_eq (continuous_poolProj (T := T)) continuous_const).inter
      (isClosed_eq h continuous_const))

lemma single_mem_sphericalK {v : FinPlace F} (hv : v ∉ T)
    {x : MGL n v.Comp} (hx : x ∈ MGL.maxK n v.Comp) :
    MGL.single v.toPlace x ∈ sphericalK n T := by
  refine ⟨MGL.mem_adelK.mpr fun u ↦ ?_, funext fun w ↦ ?_, funext fun w ↦ ?_⟩
  · rcases eq_or_ne u v.toPlace with rfl|h
    · rwa [MGL.eval_single]
    · rw [MGL.eval_single_of_ne h]
      exact Subgroup.one_mem _
  · have h : w.val.toPlace ≠ v.toPlace := fun e ↦ hv (Place.finite.inj e ▸ w.property)
    exact MGL.eval_single_of_ne h x
  · exact MGL.eval_single_of_ne (show w.toPlace ≠ v.toPlace by intro h; cases h) x

lemma proj_eq_one {k} (hk : k ∈ sphericalK n T) (w : T) :
    MGL.eval w.val.toPlace k = 1 :=
  congrFun (show poolProj T k = 1 from hk.2.1) w

lemma arch_eq_one {k} (hk : k ∈ sphericalK n T) (w : InfinitePlace F) :
    MGL.eval w.toPlace k = 1 :=
  congrFun (show MGL.arch k = 1 from hk.2.2) w

lemma sphericalK_commute {k} (hk : k ∈ sphericalK n T) (x : Pool n T) :
    k * poolInc x = poolInc x * k :=
  MGL.ext_eval fun v ↦ by
    rw [map_mul, map_mul]
    rcases place_or T v with ⟨w, rfl⟩|hv
    · rw [proj_eq_one hk w, one_mul, mul_one]
    · rw [eval_poolInc_out _ hv, one_mul, mul_one]

lemma closed_center (G : Type) [Group G] [TopologicalSpace G]
    [ContinuousMul G] [T2Space G] : IsClosed (Subgroup.center G : Set G) := by
  have : (Subgroup.center G : Set G) = ⋂ g, {x | g * x = x * g} := by
    ext
    simp only [SetLike.mem_coe, Subgroup.mem_center_iff, mem_iInter, mem_ofPred_eq]
  rw [this]
  exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const.mul continuous_id')
    (continuous_id'.mul continuous_const)

variable [NeZero n]

structure Promise (T : Finset (FinPlace F)) (χ : HeckeChar F) : Prop where
  unitary : χ.IsUnitary
  unram (v : FinPlace F) : v ∉ T → (χ.localComponent v.toPlace).Unramified

lemma Promise.spherical {χ} (h : Promise T χ) {t : Idele F}
    (ht : MGL.scalar (Fin n) t ∈ sphericalK n T) (v : Place F) :
    χ.localComponent v (t v) = 1 := by
  have one (w : Place F) (e : MGL.eval w (MGL.scalar (Fin n) t) = 1) :
      χ.localComponent w (t w) = 1 := by
    rw [eval_scalar] at e
    have he := congrArg (fun g ↦ g.val 0 0) e
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Units.val_one, Matrix.one_apply_eq] at he
    rw [show t w = 1 from Units.ext he, map_one]
  cases v with
  | infinite w => exact one w.toPlace (arch_eq_one ht w)
  | finite w =>
    by_cases hw : w ∈ T
    · exact one w.toPlace (proj_eq_one ht ⟨w, hw⟩)
    refine h.unram _ hw _ ?_
    have htw := MGL.mem_adelK.mp ht.1 w.toPlace
    rw [eval_scalar] at htw
    exact (MGL.diag_mem_maxK (fun _ : Fin n ↦ t w.toPlace)).mp htw 0

lemma Promise.trivial {χ} (h : Promise T χ) {t : Idele F}
    (ht : MGL.scalar (Fin n) t ∈ sphericalK n T) : χ.onIdele t = 1 := by
  rw [χ.onIdele_eq, tprod_congr (h.spherical ht), tprod_one]

def RatFinite (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop :=
  ∀ C : Set (MGL n (Adele F)), IsCompact C → (MGL.rat ⁻¹' C).Finite

variable {χ : HeckeChar F} (hr : RatFinite F n) (h : Promise T χ) (v : InfinitePlace F)

/-- Instantiate the Poincaré transfer geometry for GL with central character. -/
def problem (hr : RatFinite F n) (h : Promise T χ) (v : InfinitePlace F) :
    TransferProblem (MGL n (Adele F)) (MGL n F) (Idele F) (Pool n T)
      (MGL n v.Comp ⧸ Subgroup.center (MGL n v.Comp)) where
  rat := MGL.rat
  z := MGL.scalar (Fin n)
  proper := scalar_proper
  central := Matrix.GeneralLinearGroup.scalar_commute
  inc := poolInc
  pr := poolProj T
  split x := funext (eval_poolInc x)
  cinc := continuous_poolInc
  cpr := continuous_poolProj
  cut := poolCut T
  z_cut := scalar_poolCut
  K := sphericalK n T
  compact := compact_sphericalK
  k_pr _ hk := hk.2.1
  k_inc _ hk := sphericalK_commute hk
  χ := (Units.coeHom ℂ).comp χ.onIdele.toMonoidHom
  cχ := Units.continuous_val.comp χ.onIdele.continuous
  uχ _ := h.unitary _
  unram _ ht := congrArg Units.val (h.trivial ht)
  away := detect v.toPlace
  caway := QuotientGroup.continuous_mk.comp (MGL.continuous_eval _)
  away_z := detect_scalar v.toPlace
  away_inc x := detect_eq_one_of_eval v.toPlace (eval_poolInc_out x (fun _ e ↦ by cases e))
  away_k _ hk := detect_eq_one_of_eval v.toPlace (arch_eq_one hk v)
  detects a ha := by
    rw [detect_rat, Matrix.GeneralLinearGroup.center_eq_range_scalar] at ha
    obtain ⟨t, rfl⟩ := ha
    exact ⟨Idele.principal F t, Matrix.GeneralLinearGroup.map_scalar _ t,
      congrArg Units.val (χ.onIdele_principal t)⟩
  finite _ hS := finite_mod_center_gl _ hr _ Matrix.GeneralLinearGroup.scalar_commute
    ((detect v.toPlace).comp MGL.rat) (fun a ↦ (detect_rat v.toPlace a).mpr) hS

lemma problem_transfer {f} (hf : (problem hr h v).Good f) (hf1 : f 1 ≠ 0) :
    ∃ t : (problem hr h v).Transfer, t.lift f 1 ≠ 0 := by
  have := closed_center (MGL n v.Comp)
  exact (problem hr h v).exists_transfer hf hf1

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
