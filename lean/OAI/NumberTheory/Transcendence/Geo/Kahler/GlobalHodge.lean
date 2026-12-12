module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalDirac
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDolbeault
import Mathlib.Tactic.Module

/-!
# Harmonics, types and homotopy

The Kähler identity from GlobalStar gives the Laplacian as an
anticommutator either with d or with dbar, against a single operator
of type (0,-1). In particular it preserves types; also commutes
with the Lefschetz operator, hence in pure dimension the sl₂ action.
The strengths needed downstream:

* Projection P onto harmonics preserves the two degrees.
* The chain homotopy K from P to the identity preserves holomorphic degree.
* In pure dimension, Laplacian commutes with Weyl star.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Form
open Complex (I)

variable {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X]

lemma weilForm_eq (α : Form X) : weilForm α = Form.weil α :=
  form_ext fun e _ hy => by
    rw [eval_weilForm e hy, weil_def, Form.eval_weil _ (e.symm_regAt hy),
      Ext.weil_eq_pull J_apply]

variable [CompactSpace X]

@[elab_as_elim] lemma type_induction {P : Form X → Prop} (α : Form X)
    (add : ∀ α β, P α → P β → P (α+β))
    (pure : ∀ (p q : ℤ) α, α.HasType p q → P α) : P α :=
  degree_induction α add fun _ _ h =>
    HasDeg.pure_induction (P := fun β _ => P β) (fun _ _ _ _ => add _ _)
      (fun _ _ _ => pure _ _ _) h

namespace KForm

variable (τ : KForm X)

omit [CompactSpace X] in
lemma type : τ.form.HasType 1 1 := by
  suffices hproj 1 τ.form = τ.form from ⟨τ.deg, hproj_eq_self_iff.mp this⟩
  symm
  refine τ.deg.sum_hproj.symm.trans (Finset.sum_eq_single_of_mem 1 (by simp) ?_)
  intro p hp hn
  have h : I ^ (p - (2-p)) ≠ 1 := by
    rw [Finset.mem_Icc] at hp
    rcases show p=0 ∨ p=2 by omega with rfl | rfl <;>
      norm_num
  have ha := (τ.deg.type_hproj p).weil_eq
  have ht : twist I (-I) τ.form = τ.form := (weilForm_eq _).symm.trans τ.weil_eq
  rw [Form.weil, ← hproj_twist, ht] at ha
  exact (smul_eq_zero.mp (by rw [sub_smul, one_smul, ← ha, sub_self])).resolve_left (sub_ne_zero.mpr h)

lemma twist_H (c d : ℂ) (α : Form X) :
    twist c d (τ.H α) = τ.H (twist c d α) := by
  induction α using degree_induction with
  | add => simp_all only [map_add]
  | hom k α ha =>
    refine form_ext fun e _ hy => ?_
    rw [eval_twist c d _ (e.symm_regAt hy), τ.eval_H e hy, τ.eval_H e hy,
      extWeight_eq (ha.eval ..), extWeight_eq ((ha.twist c d).eval ..),
      eval_twist c d _ (e.symm_regAt hy), map_smul]

lemma Λ_twist (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) (α : Form X) :
    τ.Λ (twist c d α) = (c*d) • twist c d (τ.Λ α) := by
  let e : Form X ≃ₗ[ℂ] Form X :=
    { (twist c d).toLinearMap with
      invFun := twist c⁻¹ d⁻¹
      left_inv x := by simp [hc, hd]
      right_inv x := by simp [hc, hd] }
  refine (τ.triple.f_equivariant_scaled τ.triple e (c*d) (τ.twist_H c d) ?_ α).symm
  intro β
  change twist c d (τ.L β) = (c*d) • τ.L (twist c d β)
  rw [τ.L_apply, τ.L_apply, map_mul, τ.type.twist_eq, zpow_one, zpow_one, smul_mul_assoc]

lemma Λ_hdeg {p : ℤ} {α : Form X} (ha : α.HasHDeg p) :
    (τ.Λ α).HasHDeg (p-1) := by
  have ne : (2:ℂ) ≠ 0 := by norm_num
  have h := τ.Λ_twist 2 1 ne one_ne_zero α
  rw [ha.twist_eq, map_smul, mul_one] at h
  rw [HasHDeg, zpow_sub₀ ne, zpow_one, div_eq_inv_mul, mul_smul, h, inv_smul_smul₀ ne]

lemma Λ_type {p q : ℤ} {α : Form X} (ha : α.HasType p q) :
    (τ.Λ α).HasType (p-1) (q-1) :=
  ⟨by rw [show p-1+(q-1)=p+q-2 by omega]; exact τ.Λ_deg ha.deg, τ.Λ_hdeg ha.hdeg⟩

/-- The operator for homotopy preserving holomorphic degree. -/
def η : Module.End ℂ (Form X) :=
  (-2 * I) • (τ.Λ ∘ₗ del - del ∘ₗ τ.Λ)

omit [CompactSpace X] in
lemma η_apply (α : Form X) :
    τ.η α = (-2 * I) • (τ.Λ (del α) - del (τ.Λ α)) := by rfl

omit [CompactSpace X] in
lemma η_del (α : Form X) : del (τ.η α) + τ.η (del α) = 0 := by simp [η_apply]

omit [CompactSpace X] in
private lemma weil_d (α : Form X) :
    weilForm (d α) = I • del (weilForm α) + -I • dbar (weilForm α) := by
  simp only [weilForm_eq, Form.weil, twist_d]

lemma δ_eq (α : Form X) :
    τ.δ α = τ.η α + I • (τ.Λ (d α) - d (τ.Λ α)) := by
  obtain ⟨β, rfl⟩ := weilForm.surjective α
  rw [τ.δ_weil, map_sub, ← τ.Λ_weil]
  rw [weil_d, weil_d, ← τ.Λ_weil, τ.η_apply]
  simp only [← del_add_dbar, map_add, map_smul]
  module

omit [CompactSpace X] in
private lemma weil_L (α : Form X) : weilForm (τ.L α) = τ.L (weilForm α) := by
  rw [τ.L_apply, weilForm_mul, τ.weil_eq, τ.L_apply]

lemma δ_L (α : Form X) :
    τ.δ (τ.L α) = τ.L (τ.δ α) + (I • del α + -I • dbar α) := by
  obtain ⟨β, rfl⟩ := weilForm.surjective α
  rw [← τ.weil_L, τ.δ_weil, τ.δ_weil, map_neg, ← τ.weil_L, ← weil_d,
    neg_add_eq_sub, ← map_sub, ← map_neg]
  apply congrArg
  have h : τ.L (τ.Λ (d β)) - τ.Λ (τ.L (d β)) - d (τ.L (τ.Λ β) - τ.Λ (τ.L β)) = d β := by
    change (⁅τ.triple.e, τ.triple.f⁆ (d β)) - d (⁅τ.triple.e, τ.triple.f⁆ β) = _
    rw [τ.triple.ef]
    exact LinearMap.congr_fun τ.weight_d β
  rw [map_sub, τ.d_L] at h
  rw [map_sub, τ.d_L]
  rw [eq_sub_iff_add_eq]
  refine Eq.trans ?_ h
  abel

omit [CompactSpace X] in
lemma η_deg {k : ℤ} {α : Form X} (ha : α.HasDeg k) :
    (τ.η α).HasDeg (k-1) := by
  rw [τ.η_apply]
  refine (HasDeg.sub ?_ ?_).smul _
  · rw [show k-1 = k+1-2 by omega]; exact τ.Λ_deg ha.del
  · rw [show k-1 = k-2+1 by omega]; exact (τ.Λ_deg ha).del

lemma η_hdeg {p : ℤ} {α : Form X} (ha : α.HasHDeg p) :
    (τ.η α).HasHDeg p := by
  rw [τ.η_apply]
  refine (HasHDeg.sub ?_ ?_).smul _
  · simpa using τ.Λ_hdeg ha.del
  · simpa using (τ.Λ_hdeg ha).del

variable [T2Space X]

omit [T2Space X] in
lemma lap_L (α : Form X) : τ.lap (τ.L α) = τ.L (τ.lap α) := by
  simp only [τ.lap_apply, τ.d_L, τ.δ_L, map_add, map_smul, d_del, d_dbar, smul_neg]
  abel

omit [T2Space X] in
lemma lap_eq (α : Form X) : τ.lap α = d (τ.η α) + τ.η (d α) := by
  simp [τ.lap_apply, τ.δ_eq]
  abel

omit [T2Space X] in
lemma lap_eq_dbar (α : Form X) : τ.lap α = dbar (τ.η α) + τ.η (dbar α) := by
  rw [τ.lap_eq, ← del_add_dbar, ← del_add_dbar, map_add, add_add_add_comm, τ.η_del, zero_add]

omit [T2Space X] in
lemma lap_deg {k : ℤ} {α : Form X} (ha : α.HasDeg k) :
    (τ.lap α).HasDeg k := by
  rw [τ.lap_eq]
  exact HasDeg.add (by simpa using (τ.η_deg ha).d) (by simpa using τ.η_deg ha.d)

omit [T2Space X] in
lemma lap_hdeg {p : ℤ} {α : Form X} (ha : α.HasHDeg p) :
    (τ.lap α).HasHDeg p := by
  rw [τ.lap_eq_dbar]
  exact (τ.η_hdeg ha).dbar.add (τ.η_hdeg ha.dbar)

omit [T2Space X] in
lemma lap_type {p q : ℤ} {α : Form X} (ha : α.HasType p q) :
    (τ.lap α).HasType p q :=
  ⟨τ.lap_deg ha.deg, τ.lap_hdeg ha.hdeg⟩

omit [T2Space X] in
lemma lap_twist (a b : ℂ) (α : Form X) :
    τ.lap (twist a b α) = twist a b (τ.lap α) := by
  induction α using type_induction with
  | add => simp_all only [map_add]
  | pure _ _ _ h => rw [h.twist_eq, map_smul, (τ.lap_type h).twist_eq]

omit [T2Space X] in
lemma lap_weil (α : Form X) :
    τ.lap (weilForm α) = weilForm (τ.lap α) := by
  rw [weilForm_eq, weilForm_eq]
  exact τ.lap_twist _ _ _

/-- F-preserving homotopy. -/
def K : Module.End ℂ (Form X) := τ.η ∘ₗ τ.G

lemma K_apply (α : Form X) : τ.K α = τ.η (τ.G α) := by rfl

lemma d_K_add (α : Form X) : d (τ.K α) + τ.K (d α) = α - τ.P α := by
  rw [τ.P_apply, sub_sub_cancel, τ.lap_eq, τ.K_apply, τ.K_apply, τ.G_d]

lemma d_K_closed {α : Form X} (ha : d α = 0) : d (τ.K α) = α - τ.P α := by
  rw [← τ.d_K_add, ha, map_zero, add_zero]

omit [T2Space X] in
lemma lap_proj (k : ℤ) (α : Form X) :
    τ.lap (proj k α) = proj k (τ.lap α) := by
  induction α using type_induction with
  | add => simp_all only [map_add]
  | pure _ _ _ h =>
    rw [h.deg.proj_eq, (τ.lap_type h).deg.proj_eq]
    split
    · rfl
    · rw [map_zero]

lemma P_proj (k : ℤ) (α : Form X) :
    τ.P (proj k α) = proj k (τ.P α) :=
  τ.P_comm (proj k) (τ.lap_proj k) _

lemma P_deg {k : ℤ} {α : Form X} (ha : α.HasDeg k) : (τ.P α).HasDeg k := by
  rw [← proj_eq_self_iff, ← τ.P_proj, ha.proj_self]

lemma G_proj (k : ℤ) (α : Form X) :
    τ.G (proj k α) = proj k (τ.G α) :=
  τ.G_comm (proj k) (τ.lap_proj k) _

lemma G_deg {k : ℤ} {α : Form X} (ha : α.HasDeg k) : (τ.G α).HasDeg k := by
  rw [← proj_eq_self_iff, ← τ.G_proj, ha.proj_self]

omit [T2Space X] in
lemma lap_hproj (k : ℤ) (α : Form X) :
    τ.lap (hproj k α) = hproj k (τ.lap α) := by
  induction α using type_induction with
  | add => simp_all only [map_add]
  | pure _ _ _ h =>
    rw [h.hdeg.hproj_eq, (τ.lap_type h).hdeg.hproj_eq]
    split
    · rfl
    · rw [map_zero]

lemma P_hproj (k : ℤ) (α : Form X) :
    τ.P (hproj k α) = hproj k (τ.P α) :=
  τ.P_comm (hproj k) (τ.lap_hproj k) _

lemma P_hdeg {k : ℤ} {α : Form X} (ha : α.HasHDeg k) : (τ.P α).HasHDeg k := by
  rw [← hproj_eq_self_iff, ← τ.P_hproj, ha.hproj_self]

lemma G_hproj (k : ℤ) (α : Form X) :
    τ.G (hproj k α) = hproj k (τ.G α) :=
  τ.G_comm (hproj k) (τ.lap_hproj k) _

lemma G_hdeg {k : ℤ} {α : Form X} (ha : α.HasHDeg k) : (τ.G α).HasHDeg k := by
  rw [← hproj_eq_self_iff, ← τ.G_hproj, ha.hproj_self]

lemma P_type {p q : ℤ} {α : Form X} (ha : α.HasType p q) : (τ.P α).HasType p q :=
  ⟨τ.P_deg ha.deg, τ.P_hdeg ha.hdeg⟩

lemma K_deg {k : ℤ} {α : Form X} (ha : α.HasDeg k) : (τ.K α).HasDeg (k-1) := by
  rw [τ.K_apply]
  exact τ.η_deg (τ.G_deg ha)

lemma K_hdeg {p : ℤ} {α : Form X} (ha : α.HasHDeg p) : (τ.K α).HasHDeg p := by
  rw [τ.K_apply]
  exact τ.η_hdeg (τ.G_hdeg ha)

lemma K_hproj (p : ℤ) (α : Form X) :
    τ.K (hproj p α) = hproj p (τ.K α) := by
  induction α using type_induction with
  | add => simp_all only [map_add]
  | pure _ _ _ h =>
    rw [h.hdeg.hproj_eq, (τ.K_hdeg h.hdeg).hproj_eq]
    split
    · rfl
    · rw [map_zero]

/-! ### Harmonic stability -/

omit [T2Space X] in
lemma harmonic_bar {α : Form X} (h : α ∈ τ.harmonic) : bar α ∈ τ.harmonic := by
  rw [τ.mem_harmonic, τ.lap_bar, τ.mem_harmonic.mp h, map_zero]

omit [T2Space X] in
lemma harmonic_weil {α : Form X} (h : α ∈ τ.harmonic) : weilForm α ∈ τ.harmonic := by
  rw [τ.mem_harmonic, τ.lap_weil, τ.mem_harmonic.mp h, map_zero]

omit [T2Space X] in
lemma harmonic_hproj (p : ℤ) {α : Form X} (h : α ∈ τ.harmonic) :
    hproj p α ∈ τ.harmonic := by
  rw [τ.mem_harmonic, τ.lap_hproj, τ.mem_harmonic.mp h, map_zero]

omit [T2Space X] in
lemma harmonic_L {α : Form X} (h : α ∈ τ.harmonic) : τ.L α ∈ τ.harmonic := by
  rw [τ.mem_harmonic, τ.lap_L, τ.mem_harmonic.mp h, map_zero]

omit [T2Space X] in
lemma harmonic_hol {p : ℤ} {α : Form X} (ha : α.HasType p 0) (hc : dbar α = 0) :
    α ∈ τ.harmonic := by
  have ht : (τ.η α).HasType p (-1) :=
    ⟨by simpa [sub_eq_add_neg] using τ.η_deg ha.deg, τ.η_hdeg ha.hdeg⟩
  rw [τ.mem_harmonic, τ.lap_eq_dbar, ht.eq_zero_of_neg (Or.inr (by decide)), hc,
    map_zero, map_zero, zero_add]

omit [T2Space X] in
lemma harmonic_of_deg_zero {α : Form X} (ha : α.HasDeg 0) (hc : d α = 0) :
    α ∈ τ.harmonic :=
  τ.harmonic_hol ha.type_zero (ha.type_zero.hdeg.d_eq_zero.mp hc).2

omit [T2Space X] in
lemma harmonic_one : 1 ∈ τ.harmonic :=
  τ.harmonic_of_deg_zero hasDeg_one d_one

omit [T2Space X] in
lemma harmonic_form : τ.form ∈ τ.harmonic := by
  simpa [τ.L_apply] using τ.harmonic_L τ.harmonic_one

variable {s : ℕ}

omit [T2Space X] in
lemma lap_H (hd : PureDim X s) (α : Form X) :
    τ.lap (τ.H α) = τ.H (τ.lap α) := by
  induction α using degree_induction with
  | add => simp_all only [map_add]
  | hom _ _ ha => rw [(τ.H_eq hd).mpr ha, map_smul, (τ.H_eq hd).mpr (τ.lap_deg ha)]

omit [T2Space X] in
lemma lap_Λ (hd : PureDim X s) (α : Form X) :
    τ.lap (τ.Λ α) = τ.Λ (τ.lap α) := by
  have h : Commute τ.triple.f τ.lap :=
    τ.triple.commute_f (LinearMap.ext fun β => (τ.lap_H hd β).symm)
      (LinearMap.ext fun β => (τ.lap_L β).symm)
  exact LinearMap.congr_fun h.symm α

omit [T2Space X] in
lemma lap_w (hd : PureDim X s) (α : Form X) :
    τ.lap (τ.triple.weyl α) = τ.triple.weyl (τ.lap α) :=
  τ.triple.weyl_intertwine τ.triple τ.lap τ.lap_L (τ.lap_Λ hd) α

omit [T2Space X] in
lemma harmonic_w (hd : PureDim X s) {α : Form X} (h : α ∈ τ.harmonic) :
    τ.triple.weyl α ∈ τ.harmonic := by
  rw [τ.mem_harmonic, τ.lap_w hd, τ.mem_harmonic.mp h, map_zero]

end KForm
end OAI.NumberTheory.Transcendence.Analytic.Kahler
