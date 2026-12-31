module

public import OAI.NumberTheory.Langlands.Tensor.Perimeter.Segments
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Projection-width identity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Perimeter

open Filter
open scoped Topology

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset E} {u n v x y : E}

/-- Projection width. -/
def width (s : Finset E) (g : E) := suppFun s g + suppFun s (-g)

lemma width_neg (s : Finset E) (g : E) : width s (-g) = width s g := by
  simp [width, add_comm]

/-- Local piece of the support function. -/
lemma near_face (hs : s.Nonempty) (u : E) {a : ℝ} (ha : 0 < a) :
    suppFun s =ᶠ[𝓝 (a • u)] suppFun (face s u) := by
  obtain ⟨y,hy,ey⟩ := suppFun_attain hs u
  have h : ∀ᶠ g in 𝓝 (a • u), ∀ x ∈ s, ⟪g,x⟫ ≤ suppFun (face s u) g := by
    refine (Finset.eventually_all _).mpr fun x hx => ?_
    rcases (le_suppFun hx u).eq_or_lt with e|e
    · exact Eventually.of_forall (le_suppFun (mem_face.mpr ⟨hx,e⟩))
    · have e' : ⟪a • u,x⟫ < ⟪a • u,y⟫ := by
        rw [real_inner_smul_left, real_inner_smul_left, ← ey]
        exact mul_lt_mul_of_pos_left e ha
      have h' : ∀ᶠ g in 𝓝 (a • u), ⟪g,x⟫ < ⟪g,y⟫ :=
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds e'
      exact h'.mono fun g hg => hg.le.trans (le_suppFun (mem_face.mpr ⟨hy,ey.symm⟩) _)
  exact h.mono fun _ h' => (suppFun_le hs h').antisymm
    (suppFun_mono (face_nonempty hs u) (fun _ hx => (mem_face.mp hx).1) _)

variable [dim : Fact (Module.finrank ℝ E = 2)] {a : ℝ}

lemma inactive (hs : s.Nonempty) (hn : ‖n‖ = 1) (hn' : n ∉ edges s) (g : E) :
    width (face s n) g = 0 := by
  simp [mem_edges, hn] at hn'
  obtain ⟨x,hx⟩ := face_nonempty hs n
  have e : face s n = {x} := Finset.coe_injective (by
    simpa using hn'.eq_singleton_of_mem hx)
  simp [e, width, inner_neg_left]

lemma near_jump (hs : s.Nonempty) (hu : ‖u‖ = 1) (ha : 0 < a) :
    ∃ v, ∀ᶠ g in 𝓝 (a • u), 2 * suppFun s g - width (face s u) g = ⟪g,v⟫ := by
  obtain ⟨v,hv⟩ := face_center hs (ne_zero hu)
  refine ⟨v, ?_⟩
  filter_upwards [near_face hs u ha] with g hg
  rw [hg, width, ← hv]
  ring

lemma away_jump (hs : s.Nonempty) (hu : ‖u‖ = 1) (ha : 0 < a)
    (hn : ‖n‖ = 1) (hne : n ≠ u) (hne' : n ≠ -u) :
    ∃ v, ∀ᶠ g in 𝓝 (a • u), width (face s n) g = ⟪g,v⟫ := by
  obtain ⟨x,hx⟩ := face_nonempty (face_nonempty hs n) u
  have e : face (face s n) u = {x} := by
    refine Finset.Subset.antisymm (fun y hy => Finset.mem_singleton.mpr ?_)
      (Finset.singleton_subset_iff.mpr hx)
    by_contra h
    exact (unit_par (sub_ne_zero.mpr h) hu hn (face_sub hy hx)
      (face_sub (mem_face.mp hy).1 (mem_face.mp hx).1)).elim hne hne'
  obtain ⟨v,hv⟩ := face_center hs (ne_zero hn)
  refine ⟨x+x-v, ?_⟩
  filter_upwards [near_face (face_nonempty hs n) u ha] with g hg
  rw [width, inner_sub_right, inner_add_right, ← hv, hg, e, suppFun_singleton]
  ring

def defect (s : Finset E) (g : E) : ℝ :=
  2 * width s g - ∑ n ∈ edges s, width (face s n) g

lemma defect_local (hs : s.Nonempty) (hu : ‖u‖ = 1) (ha : 0 < a) :
    ∃ v, ∀ᶠ g in 𝓝 (a • u), defect s g = ⟪g,v⟫ := by
  classical
  have hu' : ‖-u‖ = 1 := by rwa [norm_neg]
  let M := insert u (insert (-u) (edges s))
  have normM : ∀ n ∈ M, ‖n‖ = 1 := by
    simp only [M, Finset.forall_mem_insert]
    exact ⟨hu,hu',fun _ hn => (mem_edges.mp hn).1⟩
  have plus : u ∈ M := by simp [M]
  have minus : -u ∈ M.erase u := by
    simp [M]
    intro h
    exact smul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (ne_zero hu)
      (by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp h)
  let L := (M.erase u).erase (-u)
  have away : ∀ n ∈ L, ∃ v, ∀ᶠ g in 𝓝 (a • u), width (face s n) g = ⟪g,v⟫ := by
    simp only [L, Finset.mem_erase]
    rintro n ⟨h,h',hn⟩
    exact away_jump hs hu ha (normM _ hn) h' h
  choose! v hv using away
  obtain ⟨x,hx⟩ := near_jump hs hu ha
  obtain ⟨y,hy⟩ := near_jump hs hu' ha
  refine ⟨x - y - ∑ n ∈ L, v n, ?_⟩
  rw [smul_neg] at hy
  filter_upwards [hx, (continuous_neg.tendsto _).eventually hy,
    show ∀ᶠ g in 𝓝 (a • u), ∀ n ∈ L, width (face s n) g = ⟪g,v n⟫ from
      (L.eventually_all).mpr hv] with g h₁ h₂ h₃
  rw [width_neg, inner_neg_left] at h₂
  rw [defect, Finset.sum_subset (show edges s ⊆ M from
      (Finset.subset_insert ..).trans (Finset.subset_insert ..))
      (fun _ hn hn' => inactive hs (normM _ hn) hn' _),
    ← Finset.add_sum_erase _ _ plus, ← Finset.add_sum_erase _ _ minus,
    Finset.sum_congr rfl h₃, width, inner_sub_right, inner_sub_right,
    inner_sum, ← h₁, neg_eq_iff_eq_neg.mp h₂.symm]
  ring

lemma defect_linear (hs : s.Nonempty) {g : E} (hg : g ≠ 0) :
    ∃ f : E →L[ℝ] ℝ, defect s =ᶠ[𝓝 g] f := by
  have hu : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  obtain ⟨v,hv⟩ := defect_local hs hu (norm_pos_iff.mpr hg)
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hg)] at hv
  exact ⟨innerSL ℝ v, hv.mono fun x hx => hx.trans (real_inner_comm v x)⟩

/-- Projection width of a polygon is half the sum of projection widths of edges. -/
theorem twice_width (hs : s.Nonempty) (g : E) :
    2 * width s g = ∑ n ∈ edges s, width (face s n) g := by
  rcases eq_or_ne g 0 with rfl|hg
  · simp [width]
  have A : AnalyticOnNhd ℝ (defect s) ({0}ᶜ : Set E) := by
    intro x hx
    obtain ⟨f,hf⟩ := defect_linear hs (show x ≠ 0 from hx)
    exact (f.analyticAt x).congr hf.symm
  obtain ⟨f,hf⟩ := defect_linear hs hg
  have rk := Module.one_lt_rank_of_one_lt_finrank
    (show 1 < Module.finrank ℝ E by rw [dim.out]; decide)
  have h : defect s (-g) = f (-g) :=
    A.eqOn_of_preconnected_of_eventuallyEq (fun x _ => f.analyticAt x)
      (isConnected_compl_singleton_of_one_lt_rank rk 0).isPreconnected
      hg hf (by simp [hg])
  rw [map_neg, ← hf.eq_of_nhds] at h
  simp only [defect, width_neg] at h
  linarith

end OAI.NumberTheory.Langlands.Tensor.Perimeter
