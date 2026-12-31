module

public import OAI.NumberTheory.Langlands.Profile.Zoom
import OAI.NumberTheory.Langlands.Profile.Translate
public import OAI.NumberTheory.Langlands.Profile.Maximal
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Spreading a partial inner enclosure

A family of zooms of a large subprofile cover every slightly smaller
target, quantitatively and a.e.
-/

public section

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup Function _root_.MeasureTheory Set Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]

/-- A closed lower join ideal contains B if it contains intersections
with all zooms of F over W, provided F is sufficiently large.
The margin is measured at the source, on the target support. -/
lemma zoom_cover {W : Set (TimeGroup G)} {X B F : Profile G} {δ : ℝ}
    {p : Profile G → Prop}
    (meas : MeasurableSet W) (fin : kappa G W ≠ ⊤)
    (margin : ∀ z ∈ W, ∀ u ∈ support B, B u * scale z + δ ≤ X (z⁻¹ * u))
    (loss : (X-F).mass < (kappa G).real W * δ)
    (base : p 0)
    (join : ∀ {a b}, p a → p b → p (a ⊔ b))
    (closed : IsClosed {a | p a})
    (haveZoom : ∀ z ∈ W, p (B ⊓ F.zoom z)) : p B := by
  obtain ⟨H,h,good,largest⟩ := mass_maximal (B := B) base
    (fun _ pn _ _ t => closed.mem_of_tendsto t (.of_forall pn))
  have h1 : ∀ᵐ z ∂(kappa G).restrict W, ∀ᵐ u ∂kappa G, (B ⊓ F.zoom z) u ≤ H u := by
    filter_upwards [ae_restrict_mem meas] with z hz
    have a := largest ((B ⊓ F.zoom z) ⊔ H) le_sup_right (sup_le inf_le_left h)
      (join (haveZoom z hz) good)
    rw [mass_sup,add_le_iff_nonpos_left] at a
    exact (mass_sub_eq_zero_iff ..).mp (le_antisymm a (mass_nonneg _))
  have hm : MeasurableSet {x : TimeGroup G × TimeGroup G | (B ⊓ F.zoom x.1) x.2 ≤ H x.2} := by
    simp only [inf_apply,zoom_apply]
    exact measurableSet_le ((B.measurable.comp measurable_snd).min
      ((F.measurable.comp (measurable_fst.inv.mul measurable_snd)).div
        (continuous_scale.measurable.comp measurable_fst))) (H.measurable.comp measurable_snd)
  suffices e : H.toFun =ᵐ[kappa G] B.toFun by
    have ht : Tendsto (fun _ : ℕ => H) atTop (𝓝 B) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact (dist_eq_zero_iff _ _).mpr e ▸ tendsto_const_nhds
    exact closed.mem_of_tendsto ht (.of_forall fun _ => good)
  filter_upwards [(Measure.ae_ae_comm hm).mp h1] with u hu
  refine le_antisymm (h u) (le_of_not_gt fun bad => loss.not_ge ?_)
  let L := (X-F).check.left u
  calc
    _ = ∫ _z in W, δ ∂kappa G := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ z in W, L z ∂kappa G := by
      refine integral_mono_ae (integrableOn_const fin) L.integrable.restrict ?_
      filter_upwards [hu,ae_restrict_mem meas] with z hz zW
      have le := ((min_le_iff.mp hz).resolve_left bad.not_ge).trans bad.le
      rw [zoom_apply, div_le_iff₀ (scale_pos z)] at le
      have r := margin z zW u (((H.nonneg_apply u).trans_lt bad).ne')
      simp only [L,left_apply,check_apply,mul_inv_rev,inv_inv,sub_apply]
      exact le_max_of_le_left (by linarith only [r,le])
    _ ≤ L.mass := setIntegral_le_integral L.integrable (.of_forall L.nonneg)
    _ = _ := by simp only [L,mass_left,mass_check]

end OAI.NumberTheory.Langlands.Profile
