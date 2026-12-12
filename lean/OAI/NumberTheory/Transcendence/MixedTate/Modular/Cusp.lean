module

public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.HPlot
public import OAI.NumberTheory.Transcendence.Geo.An.Immersion
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.An.IFT
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral
import Mathlib.Topology.Connected.PathConnected

/-!
# Disk charts on the compact modular curve

Also basic topology, diamond maps, and the rational cusp.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function Periodic
open UpperHalfPlane Filter Topology Metric CongruenceSubgroup
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Analytic

lemma ChartAt.iso {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y]
    [Plots Y] {x : X} {f : X → Y} (h : ChartAt f x) : HolIsoAt f x := by
  obtain ⟨e, he, rfl⟩ := h
  exact e.holIsoAt he

namespace CurveModel

variable {M : ℕ} (S : CurveModel M)

include S in
lemma neZero : NeZero M := ⟨by have := S.hM; omega⟩

lemma chart_inc (y : S.Y.pt Qc) : ChartAt S.inc.pt y :=
  have : Nonempty (S.Y.π.An Qc) := ⟨y⟩
  ⟨S.inc.hom.anOpenChart S.inc.over, Set.mem_univ _, rfl⟩

/-- Compact uniformization on upper half plane. -/
def ub : ℍ → S.X.pt Qc := S.inc.pt ∘ S.u

lemma chart_ub (z : ℍ) : ChartAt S.ub z :=
  (S.chart_inc _).comp (S.chart_u_upper _)

lemma ub_eq_iff {z w : ℍ} :
    S.ub z = S.ub w ↔ ∃ γ ∈ Gamma1 M, γ • z = w :=
  (S.inc.isOpenEmbedding_pt Qc).injective.eq_iff.trans S.u_eq_iff

lemma ub_gamma {γ : SL(2,ℤ)} (h : γ ∈ Gamma1 M) (z : ℍ) :
    S.ub (γ • z) = S.ub z :=
  (S.ub_eq_iff.mpr ⟨γ, h, rfl⟩).symm

lemma range_ub : Set.range S.ub = Set.range S.inc.pt := by
  rw [ub, Set.range_comp, S.surj_u.range_eq, Set.image_univ]

variable (γ : SL(2,ℤ))

lemma width_posR : 0 < (S.width γ : ℝ) := Nat.cast_pos.mpr (S.width_pos γ)

def q (z : ℍ) : ℂ := qParam (S.width γ) z

lemma q_mem (z : ℍ) : S.q γ z ∈ ball 0 1 :=
  mem_ball_zero_iff.mpr (norm_qParam_lt_one (S.width_posR _) z.im_pos)

lemma exists_q {x : ℂ} (hx : x ∈ ball 0 1) (hx0 : x ≠ 0) :
    ∃ z : ℍ, S.q γ z = x :=
  ⟨⟨_, im_invQParam_pos_of_norm_lt_one (S.width_posR _) (mem_ball_zero_iff.mp hx) hx0⟩,
    qParam_right_inv (S.width_posR _).ne' hx0⟩

lemma disk_q' (z : ℍ) : S.disk γ (S.q γ z) = S.ub (γ • z) :=
  S.disk_q γ z

lemma q_limit : Tendsto (S.q γ) atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty (S.width_posR _)

lemma ub_limit : Tendsto (fun z => S.ub (γ • z)) atImInfty (𝓝 (S.disk γ 0)) := by
  simp_rw [← disk_q']
  exact (S.chart_disk _).continuousAt.tendsto.comp (S.q_limit _)

lemma qIso (z : ℍ) : HolIsoAt (S.q γ) z := by
  have hn := S.width_posR γ
  have hd := Modular.derivQ (S.width γ)
  refine HolIsoAt.comp (g := qParam _) (.of_fderiv_bijective ?_ ?_) (chart_upper_coe z).iso
  · exact holAt_iff.mpr (Differentiable.analyticAt (fun z => (hd z).differentiableAt) _)
  rw [(hd _).hasFDerivAt.fderiv]
  refine (Equiv.mulRight₀ _ ?_).bijective
  exact (mul_ne_zero (Complex.exp_ne_zero _)
    (div_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast hn.ne')))

lemma diskIso {x : ℂ} (hx : x ∈ ball 0 1) : HolIsoAt (S.disk γ) x := by
  rcases eq_or_ne x 0 with rfl|hx0
  · exact (S.chart_disk _).iso
  obtain ⟨z, rfl⟩ := S.exists_q γ hx hx0
  refine (S.qIso γ z).comp_iff.mp ?_
  rw [show S.disk γ ∘ S.q γ = S.ub ∘ (γ • ·) from funext (S.disk_q' _)]
  exact (S.chart_ub _).iso.comp (chart_smul_SL _ _).iso

lemma diskCusp : S.disk γ 0 ∉ Set.range S.ub := by
  rw [range_ub, ← Set.mem_compl_iff, S.cusps]
  exact ⟨γ,rfl⟩

lemma diskOpen {x : ℂ} (hx : x ∈ ball 0 1) :
    S.disk γ x ∈ Set.range S.ub ↔ x ≠ 0 := by
  constructor
  · rintro h rfl; exact S.diskCusp _ h
  intro hx0
  obtain ⟨z, rfl⟩ := S.exists_q γ hx hx0
  rw [disk_q']
  exact Set.mem_range_self _

lemma exists_center {b : S.X.pt Qc} (hb : b ∉ Set.range S.ub) :
    ∃ γ, S.disk γ 0 = b := by
  rwa [range_ub, ← Set.mem_compl_iff, S.cusps] at hb

lemma exists_disk (b : S.X.pt Qc) : ∃ γ x, x ∈ ball 0 1 ∧ S.disk γ x = b := by
  by_cases h : b ∈ Set.range S.ub
  · obtain ⟨z,rfl⟩ := h
    exact ⟨1, _, S.q_mem 1 z, by rw [disk_q', one_smul]⟩
  obtain ⟨δ,hδ⟩ := S.exists_center h
  exact ⟨δ, _, mem_ball_self zero_lt_one, hδ⟩

lemma dense_ub : DenseRange S.ub := by
  intro b
  by_cases h : b ∈ Set.range S.ub
  · exact subset_closure h
  obtain ⟨δ,rfl⟩ := S.exists_center h
  exact mem_closure_of_tendsto (S.ub_limit δ) (.of_forall fun z => Set.mem_range_self _)

lemma dense_inc : DenseRange (S.inc.pt : _ → S.X.pt Qc) := by
  rw [DenseRange, ← range_ub]; exact S.dense_ub

lemma center_eq (h : γ ∈ Gamma1 M) : S.disk γ 0 = S.disk 1 0 := by
  have h₁ := S.ub_limit 1
  have hγ := S.ub_limit γ
  simp_rw [one_smul] at h₁
  simp_rw [S.ub_gamma h] at hγ
  exact tendsto_nhds_unique hγ h₁

instance : PathConnectedSpace (S.Y.pt Qc) :=
  S.surj_u.pathConnectedSpace (continuous_iff_continuousAt.mpr fun z =>
    (S.chart_u_upper z).continuousAt)

instance : PathConnectedSpace (S.X.pt Qc) := by
  rw [pathConnectedSpace_iff_univ]
  refine ⟨S.ub I, Set.mem_univ _, fun b _ => ?_⟩
  obtain ⟨δ,x,hx,rfl⟩ := S.exists_disk b
  have h : IsPathConnected (S.disk δ '' ball 0 1) :=
    ((convex_ball ..).isPathConnected ⟨x,hx⟩).image' (fun _ hx =>
      (S.diskIso δ hx).holAt.continuousAt.continuousWithinAt)
  rw [joinedIn_univ]
  refine (h.joinedIn _ ?_ _ ⟨x,hx,rfl⟩).joined
  exact ⟨_, S.q_mem δ (δ⁻¹ • I), by rw [disk_q', smul_inv_smul]⟩

variable (g : Gamma0 M)

lemma diamondY_cancel (y : S.Y.pt Qc) :
    (S.diamondY g⁻¹).pt ((S.diamondY g).pt y) = y := by
  obtain ⟨z,rfl⟩ := S.surj_u y
  rw [diamond_u, diamond_u, Subgroup.coe_inv, inv_smul_smul]

lemma diamondX_ub (z : ℍ) :
    (S.diamondX g).pt (S.ub z) = S.ub (g.val • z) := by
  change (S.diamondX g).pt (S.inc.pt _) = _
  rw [← SFT.pt_comp, ← diamond_inc, SFT.pt_comp, diamond_u]
  rfl

lemma diamondX_cancel (b : S.X.pt Qc) :
    (S.diamondX g⁻¹).pt ((S.diamondX g).pt b) = b := by
  refine S.dense_ub.induction_on b
    (isClosed_eq (((S.diamondX g⁻¹).continuous_pt _).comp
      ((S.diamondX g).continuous_pt _)) continuous_id) ?_
  intro z
  rw [diamondX_ub, diamondX_ub, Subgroup.coe_inv, inv_smul_smul]

lemma diamondX_disk :
    (S.diamondX g).pt (S.disk γ 0) = S.disk (g.val * γ) 0 := by
  have h := (((S.diamondX g).continuous_pt Qc).tendsto _).comp (S.ub_limit γ)
  simp_rw [Function.comp_def, diamondX_ub, ← mul_smul] at h
  exact tendsto_nhds_unique h (S.ub_limit (g.val * γ))

lemma exists_cusp : ∃ b : S.X.ratPt, S.X.ratMap Qc b = S.disk 1 0 := by
  obtain ⟨x, hx⟩ : ∃ x : S.X.X.pt ℚ, x.map (algebraMap ℚ ℂ) = (S.disk 1 0).val := by
    rw [Scheme.pt.exists_map_field_iff]
    intro r hr
    rw [Scheme.pt.mem_range_eval_iff] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    simpa using S.rational ht 0
  have e : S.X.π.pt x = Sp.pt (.id ℚ) :=
    (Sp.pt_toRingHom _).symm.trans (congrArg Sp.pt (Subsingleton.elim _ _))
  refine ⟨⟨x,e⟩, Subtype.ext ?_⟩
  rw [SFT.val_ratMap, show Qc.toRingHom = algebraMap ℚ ℂ from Subsingleton.elim _ _]
  exact hx

lemma nonempty_ratPt : Nonempty S.X.ratPt :=
  ⟨S.exists_cusp.choose⟩

end CurveModel
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
