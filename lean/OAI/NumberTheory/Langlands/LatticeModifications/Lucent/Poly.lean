module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Spectrum
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Convolution
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
Polyhedral denominator queries.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open MeasureTheory

abbrev Faces (ι : Type) := List ((ι → ℝ) × ℝ)

variable {ι : Type}

def roofCut {α : Type*} [SemilatticeSup α] (V : (ι → ℝ) → ℝ → α) :
    Faces ι → α
  | [] => V 0 0
  | p :: L => V p.1 p.2 ⊔ roofCut V L

lemma roof_mono {α : Type*} [SemilatticeSup α] {V V' : (ι → ℝ) → ℝ → α}
    (h : ∀ u t, V u t ≤ V' u t) (L : Faces ι) : roofCut V L ≤ roofCut V' L := by
  induction L with
  | nil => exact h 0 0
  | cons _ _ ih => exact sup_le_sup (h _ _) ih

variable [Fintype ι]

def roof (L : Faces ι) (x : ι → ℝ) := roofCut (fun u h => h-u ⬝ᵥ x) L
def skim (L : Faces ι) (h : ℝ) (x : ι → ℝ) := max (h - roof L x) 0

lemma roof_nil (x : ι → ℝ) : roof [] x = 0 := by simp [roof, roofCut]
lemma roof_cons (p) (L : Faces ι) (x) : roof (p::L) x = max (p.2 - p.1 ⬝ᵥ x) (roof L x) := rfl

lemma roof_le (L : Faces ι) (x : ι → ℝ) (t : ℝ) :
    roof L x ≤ t ↔ 0 ≤ t ∧ ∀ p ∈ L, p.2 - p.1 ⬝ᵥ x ≤ t := by
  induction L with
  | nil => simp [roof_nil]
  | cons _ _ ih =>
    simp only [roof_cons, max_le_iff, ih, List.forall_mem_cons]
    exact and_left_comm

lemma roof_nonneg (L : Faces ι) (x) : 0 ≤ roof L x := ((roof_le L x _).mp le_rfl).1

lemma roof_continuous (L : Faces ι) : Continuous (roof L) := by
  induction L with
  | nil => simp only [funext (roof_nil (ι := ι))]; exact continuous_const
  | cons p L ih =>
    rw [funext (roof_cons p L)]
    unfold dotProduct
    fun_prop

/-- If a face (u,k) gets the discount u·ℓ, then read at x it has
the old value at x+ℓ. -/
def discountFaces (L : Faces ι) (l : ι → ℝ) : Faces ι :=
  L.map fun p => (p.1, p.2 - p.1 ⬝ᵥ l)

lemma roof_discount (L : Faces ι) (l x : ι → ℝ) :
    roof (discountFaces L l) x = roof L (x + l) := by
  unfold discountFaces
  induction L with
  | nil => simp [roof_nil]
  | cons p L ih => rw [List.map_cons, roof_cons, roof_cons, ih, dotProduct_add, add_comm (p.1 ⬝ᵥ x), sub_add_eq_sub_sub]

lemma skim_discount (L : Faces ι) (l : ι → ℝ) (h : ℝ) (x) :
    skim (discountFaces L l) h x = skim L h (x+l) := by rw [skim, skim, roof_discount]

lemma roof_ball (z : ι → ℝ) (s r : ℝ) (hs : 0 < s) (hr : 0 ≤ r) :
    ∃ L, ∀ x, roof L x = max (s * ‖x-z‖ - r) 0 := by
  classical
  let f (i : ι) : (ι → ℝ) × ℝ := (Pi.single i s, s*z i - r)
  let g (i : ι) : (ι → ℝ) × ℝ := (Pi.single i (-s), -(s*z i) - r)
  let l := (Finset.univ : Finset ι).toList
  refine ⟨l.map f ++ l.map g, fun x => ?_⟩
  apply eq_of_forall_ge_iff
  intro t
  rw [roof_le, max_comm, max_le_iff]
  apply and_congr_right
  intro ht
  rw [sub_le_iff_le_add, mul_comm, ← le_div_iff₀ hs,
    pi_norm_le_iff_of_nonneg (by positivity)]
  simp only [List.mem_append, List.mem_map, l, Finset.mem_toList, Finset.mem_univ, true_and,
    Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor
  · intro h i
    have a := h _ (.inl ⟨i,rfl⟩)
    have b := h _ (.inr ⟨i,rfl⟩)
    simp only [f,g,single_dotProduct] at a b
    rw [neg_le, le_div_iff₀ hs, le_div_iff₀ hs]
    constructor <;> linarith
  · intro h p hp
    rcases hp with ⟨i,rfl⟩|⟨i,rfl⟩
    · simp only [f,single_dotProduct]
      have a := (le_div_iff₀ hs).mp (neg_le.mp (h i).1)
      linarith
    · simp only [g,single_dotProduct]
      have a := (le_div_iff₀ hs).mp (h i).2
      linarith

lemma roof_norm (z : ι → ℝ) : ∃ L, ∀ x, roof L x = ‖x-z‖ := by
  simpa using roof_ball z 1 0 one_pos le_rfl

/-- Barrier zero near x and ≥1 outside U. -/
lemma roof_near {z : ι → ℝ} {U} (h : U ∈ 𝓝 z) :
    ∃ L, (∀ᶠ x in 𝓝 z, roof L x = 0) ∧ ∀ x, x ∉ U → 1 ≤ roof L x := by
  obtain ⟨ε,he,g⟩ := Metric.mem_nhds_iff.mp h
  let s := 2/ε
  have hs : 0 < s := div_pos two_pos he
  obtain ⟨L,e⟩ := roof_ball z s 1 hs zero_le_one
  refine ⟨L,?_,?_⟩
  · have t : Continuous (fun x => s*‖x-z‖) := by fun_prop
    filter_upwards [(t.tendsto z).eventually_le_const (show s*‖z-z‖ < 1 by simp)] with x hx
    rw [e, max_eq_right (sub_nonpos.mpr hx)]
  · intro x hx
    have le : ε ≤ ‖x-z‖ := le_of_not_gt fun h =>
      hx (g (by rwa [Metric.mem_ball, dist_eq_norm]))
    rw [e]
    apply le_max_of_le_left
    linarith [mul_le_mul_of_nonneg_left le hs.le, show s*ε = 2 from div_mul_cancel₀ _ he.ne']

namespace Spectrum
variable {C : Ac} [Abel C] [EMeasured C] {X : C} {a : Shutter X} (S : Spectrum a ι)

lemma roof_reads (L : Faces ι) : S.Reads (roof L) (roofCut S.plane L) := by
  induction L with
  | nil => exact S.read_plane 0 0
  | cons p L ih => exact S.sup (S.read_plane p.1 p.2) ih

lemma gap_roof (L : Faces ι) (h : ℝ) :
    (elen C).eGap (S.plane 0 h) (roofCut S.plane L) =
      ENNReal.ofReal (∫ x, skim L h x ∂S.μ) :=
  S.eGap (S.read_const h) (S.roof_reads L)

lemma mask_le_of_compact {r} (hr : MeasurableSet r) (w : Sb X)
    (h : ∀ K, K ⊆ r → IsCompact K → S.mask K ≤ w) : S.mask r ≤ w := by
  rw [← (elen_faithful C).eGap_eq_zero]
  by_contra g
  obtain ⟨K,hK,hc,hμ⟩ := hr.exists_isCompact_sdiff_lt (measure_ne_top S.μ _) g
  have l := (elen C).eGap_anti_right (S.mask r) (h K hK hc)
  rw [S.eGap_mask hr hc.measurableSet] at l
  exact hμ.not_ge l

lemma le_mask_compl_of_compact {r} (hr : MeasurableSet r) (w : Sb X)
    (h : ∀ K, K ⊆ r → IsCompact K → w ≤ S.mask Kᶜ) : w ≤ S.mask rᶜ := by
  rw [← (elen_faithful C).eGap_eq_zero]
  by_contra g
  obtain ⟨K,hK,hc,hμ⟩ := hr.exists_isCompact_sdiff_lt (measure_ne_top S.μ _) g
  have l := (elen C).eGap_mono_left (h K hK hc) (S.mask rᶜ)
  rw [S.eGap_mask hc.measurableSet.compl hr.compl, show Kᶜ \ rᶜ = r \ K by ext; simp [and_comm]] at l
  exact hμ.not_ge l

lemma le_mask_compl_of_roofs {r} (hr : MeasurableSet r) (w : Sb X)
    (hi : w ≤ S.plane 0 1)
    (loc : ∀ x ∈ r, ∃ L, (∀ᶠ y in 𝓝 x, roof L y = 0) ∧ w ≤ roofCut S.plane L) :
    w ≤ S.mask rᶜ := by
  apply S.le_mask_compl_of_compact hr
  intro K hk hc
  have h : ∃ U, K ⊆ U ∧ MeasurableSet U ∧ w ≤ S.mask Uᶜ := by
    refine hc.induction_on ?_ ?_ ?_ ?_
    · exact ⟨∅, Subset.rfl, MeasurableSet.empty, by rwa [compl_empty, mask_univ]⟩
    · rintro _ _ sub ⟨U,hU,m,l⟩
      exact ⟨U,sub.trans hU,m,l⟩
    · rintro _ _ ⟨U,hU,m,l⟩ ⟨V,hV,n,j⟩
      refine ⟨U ∪ V, union_subset_union hU hV, m.union n, ?_⟩
      rw [compl_union, S.mask_inter m.compl n.compl]
      exact le_inf l j
    · intro x hx
      obtain ⟨L,e,g⟩ := loc x (hk hx)
      let U := {y | roof L y = 0}
      have m : MeasurableSet U := measurableSet_eq_fun (roof_continuous L).measurable measurable_const
      refine ⟨U, nhdsWithin_le_nhds e, U, Subset.rfl, m, (le_inf hi g).trans ?_⟩
      rw [S.le_iff (S.inf (S.read_const _) (S.roof_reads _)) (S.read_mask m.compl)]
      apply Eventually.of_forall
      intro y
      by_cases hy : y ∈ U
      · simp [hy, show roof L y = 0 from hy]
      · simp [hy]
  obtain ⟨U,hU,m,l⟩ := h
  exact l.trans (S.mask_mono m.compl hc.measurableSet.compl (compl_subset_compl.mpr hU))

lemma mask_mono_plane (T : Spectrum a ι) (h : ∀ u k, S.plane u k ≤ T.plane u k)
    {r} (hr : MeasurableSet r) : S.mask r ≤ T.mask r := by
  apply S.mask_le_of_compact hr
  intro K hk hc
  apply le_trans _ (T.mask_mono hc.measurableSet hr hk)
  conv_rhs => rw [← compl_compl K]
  apply T.le_mask_compl_of_roofs hc.measurableSet.compl
  · apply le_trans _ (h 0 1)
    rw [← S.mask_univ]
    exact S.mask_mono hc.measurableSet MeasurableSet.univ (subset_univ _)
  · intro x hx
    obtain ⟨L,e,g⟩ := roof_near (hc.isClosed.isOpen_compl.mem_nhds hx)
    refine ⟨L,e, le_trans ?_ (roof_mono h L)⟩
    rw [S.le_iff (S.read_mask hc.measurableSet) (S.roof_reads L)]
    exact Eventually.of_forall fun y => indicator_apply_le'
      (fun hy => g y (not_not.mpr hy)) (fun _ => roof_nonneg ..)

end Spectrum

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
