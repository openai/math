module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TiltEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SmoothMetrics
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Double

/-!
# Turning one side of a pillow
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open scoped ContDiff

namespace Tilt
variable (p : Tilt)

abbrev standard := Mesh.pair false

def E : Edge Bool ≃ Edge Bool where
  toFun e := (e.1, cond e.1 e.2 (p.perm e.2))
  invFun e := (e.1, cond e.1 e.2 (p.perm.symm e.2))
  left_inv := by rintro ⟨_|_,_⟩ <;> simp
  right_inv := by rintro ⟨_|_,_⟩ <;> simp

/-- Pillow with tilted first face. -/
def mesh : Mesh Bool where
  neg b := cond b true p.neg
  twin e := p.E.symm (standard.twin (p.E e))
  rim := ∅
  invol e := by simp
  fixed _ h := h.elim

def face (b : Bool) : ℂ ≃ₜ ℂ := cond b (Homeomorph.refl _) p.φ

lemma face_maps (b) : MapsTo (p.face b) patch patch := by
  cases b
  · exact p.maps
  · exact mapsTo_id _

lemma face_back (b) : MapsTo (p.face b).symm patch patch := by
  cases b
  · exact p.back
  · exact mapsTo_id _

lemma side_face (e : Edge Bool) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    p.face e.1 (p.mesh.side e t) = standard.side (p.E e) t := by
  obtain ⟨_|_,j⟩ := e
  · exact p.side j t ht
  · rfl

lemma twin (e) : p.E (p.mesh.twin e) = standard.twin (p.E e) := by simp [mesh]

def facings : Cloth Bool := fun b => cond b (fun _ => 1) p.cloth

lemma fits_iff {S : Type*} (q : Bool → ℂ → S) :
    p.mesh.Fits (fun i => q i ∘ p.face i) ↔ standard.Fits q := by
  unfold Mesh.Fits
  simp only [Function.comp_apply]
  constructor
  · intro h e _ t ht
    obtain ⟨e,rfl⟩ := p.E.surjective e
    rw [← p.twin, ← p.side_face _ ht, ← p.side_face _ (one_sub_mem ht)]
    exact h (show e ∉ ∅ by simp) t ht
  · intro h e _ t ht
    rw [p.side_face _ ht, p.side_face _ (one_sub_mem ht), p.twin]
    exact h (show p.E e ∉ ∅ by simp) t ht

lemma rel {i j z w}
    (h : standard.Rel (i,p.face i z) (j,p.face j w)) : p.mesh.Rel (i,z) (j,w) := by
  have key : standard.Fits (fun k x => p.mesh.Rel (i,z) (k,(p.face k).symm x)) := by
    rw [← p.fits_iff]
    simpa [Function.comp_def] using p.mesh.fits_rel (i,z)
  have e := key.rel h
  simp only [Homeomorph.symm_apply_apply] at e
  exact Eq.mp e (.refl _)

lemma realizes {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {q : Bool → ℂ → S} (hq : standard.Realizes (fun _ _ => 1) q) :
    p.mesh.Realizes p.facings (fun i => q i ∘ p.face i) where
  continuous i := (hq.continuous i).comp (p.face i).continuous.continuousOn (p.face_maps i)
  fits := (p.fits_iff q).mpr hq.fits
  surj x := by
    obtain ⟨i,z,hz,rfl⟩ := hq.surj x
    exact ⟨i,_,p.face_back i hz,by simp⟩
  inj _ _ _ _ hz hw e := p.rel (hq.inj (p.face_maps _ hz) (p.face_maps _ hw) e)
  closed := rfl
  smooth := smooth_iff.mpr (by rintro (_|_); exact p.good; exact good_one)
  conform i c z hz h := by
    cases i
    · obtain ⟨d,a,ha,g⟩ := hq.conform false c _ (p.inside hz) h
      refine ⟨d.comp z p.smooth.contDiffAt,a,ha, fun v => ?_⟩
      change fderiv ℝ ((c.symm ∘ q false) ∘ p.φ) z v =
        a * (if p.neg then star (p.cloth z v) else p.cloth z v)
      rw [p.cloth_at, fderiv_comp z (d.differentiableAt (by simp)) (p.deriv z)]
      exact g _
    · exact hq.conform true c z hz h

universe u
variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]

lemma letter [ConformalMeshes] [Sway.{u}]
    {b} (h : Letter b) {f : ℂ → X} (hf : Thick f) :
    p.sign * b f = b (f ∘ p.φ) := by
  obtain ⟨_,_,_,_,q,hq,F,hF⟩ :=
    ConformalMeshes.house (Mesh.closed_pair false) smooth_flat (Mesh.fits_pair false f)
  obtain ⟨K,hK⟩ := hf.comp p.thick p.maps
  obtain ⟨L,hL⟩ := hf
  let g i := f ∘ p.face i
  have lip : FaceLip (max K L) g := by
    rintro (_|_)
    · exact hK.weaken (le_max_left ..)
    · exact hL.weaken (le_max_right ..)
  have h₁ := h.closed hq F (f := fun _ => f) (fun _ => hL) hF
  have h₂ := h.closed (p.realizes hq) F lip (fun i _ hz => hF i (p.face_maps i hz))
  have g₁ : g true = f := rfl
  have g₀ : g false = f ∘ p.φ := rfl
  simp [MeshGluing.charge, tsum_fintype, Mesh.sign, Mesh.neg_pair] at h₁
  simp [MeshGluing.charge, tsum_fintype, Mesh.sign, mesh, facings, g₁, g₀, p.energy_eq] at h₂
  cases e : p.neg <;> simp [sign,e] at h₂ ⊢ <;> linarith

end Tilt

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
