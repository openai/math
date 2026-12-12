module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DoubledTriangle
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RegularPullback
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.GlobalDensity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaBounds

/-!
# From invariance of totals to invariance of densities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
universe u
variable {X : Type u}

namespace Tilt
variable (p : Tilt)

def bent (B : Form X) : Form X :=
  ⟨fun f z => p.sign * (|(fderiv ℝ p.φ z).det| * B.beta (f ∘ p.φ.symm) (p.φ z))⟩

lemma bent_at (B : Form X) (g) (z) :
    (p.bent B).beta (g ∘ p.φ) z = B.beta g (p.φ z) * (fderiv ℝ p.φ z).det := by
  have e : (g ∘ p.φ) ∘ p.φ.symm = g := funext fun _ => by simp
  simp only [bent, e, ← mul_assoc, p.jac]
  rw [mul_comm]

lemma after (f : ℂ → X) : (f ∘ p.φ.symm) ∘ p.φ = f := funext fun _ => by simp

variable [MetricSpace X] [Hop] [Sway.{u}] {B : Form X}

lemma drop (h : Drop B) : Drop (p.bent B) where
  integrable hf :=
    Integrable.const_mul (p.mass_integrable (h.integrable (hf.comp p.thick_inv p.back))) _
  le {f} hf := by
    rw [vol_patch]
    filter_upwards [
      Hop.ae isOpen_interior measurableSet_patch (p.inside.mono_right interior_subset)
        p.smooth.contDiffOn (fun z _ => p.nonzero z) (h.le (hf.comp p.thick_inv p.back))]
      with z hz
    rw [← p.after f, p.bent_at, abs_mul, Sway.jac _ (p.one z) (p.nonzero z)]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  germ hf hg s hs hi eq := by
    have ho := p.φ.isOpenMap s hs
    have he := h.germ (hf.comp p.thick_inv p.back) (hg.comp p.thick_inv p.back) ho
      (image_subset_iff.mpr (fun _ hz => p.inside (hi hz))) (by
        rintro _ ⟨z,hz,rfl⟩
        simpa using eq hz)
    filter_upwards [
      Hop.ae hs ho.measurableSet (mapsTo_image _ _) p.smooth.contDiffOn
        (fun z _ => p.nonzero z) he] with z hz
    simp only [bent, hz]

variable [WSpace X] [Space X] [ConformalMeshes] [Drops.{u}]

lemma follows (h : Ink B) {f} (hf : Thick f) :
    B.beta f =ᵐ[volume.restrict patch] (p.bent B).beta f := by
  refine Drops.unique h.toDrop (p.drop h.toDrop) ?_ hf
  intro g hg
  have e := p.letter h.toLetter (hg.comp p.thick_inv p.back)
  rw [p.after] at e
  simp only [bent, Form.total, integral_const_mul, p.mass]
  exact e.symm

end Tilt

theorem InvariantDensities.of_prerequisites [Swivel] [Hop] [Sway.{u}] [ConformalMeshes] [Drops.{u}] : InvariantDensities.{u} where
  fit {X} _ _ _ {B} h := {
    h.toDrop with
    natural := by
      intro f g hf hg s hs hi e m he hd eq
      refine ae_here fun z hz => ?_
      obtain ⟨p,hp⟩ := Swivel.extend (hi hz) (hs.mem_nhds hz) he (m hz) (hd z hz)
      let t := s ∩ interior {w | p.φ w = e w}
      have ht : IsOpen t := hs.inter isOpen_interior
      have ip : t ⊆ interior patch := inter_subset_left.trans hi
      have em : EqOn p.φ e t :=
        fun w hw => show w ∈ {w | p.φ w = e w} from interior_subset hw.2
      have germ : EqOn f (g ∘ p.φ) t := fun _ hw =>
        (eq hw.1).trans (congrArg g (em hw).symm)
      have thick := hg.comp p.thick p.maps
      refine ⟨t,ht,⟨hz,mem_interior_iff_mem_nhds.mpr hp⟩,?_⟩
      filter_upwards [ae_restrict_mem ht.measurableSet, h.germ hf thick ht ip germ,
        ae_mono (Measure.restrict_mono (ip.trans interior_subset) le_rfl) (p.follows h thick)]
        with w hw hw' hw''
      rw [hw', hw'', p.bent_at, em hw, (em.eventuallyEq_of_mem (ht.mem_nhds hw)).fderiv_eq]
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
