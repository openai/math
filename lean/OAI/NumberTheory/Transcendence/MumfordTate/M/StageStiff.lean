module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.StageComplex
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Stiffness on the stage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Stage

open AlgebraicGeometry CategoryTheory Betti

variable (S : Stage)

lemma proper_atLine (i) : IsProper (S.atLine.X i).π :=
  have := S.projective_atLine i
  IsProjective.isProper _

lemma proper_atChart (c : S.Chart) (i) : IsProper ((S.atChart c).X i).π :=
  have := S.projective_atChart c i
  IsProjective.isProper _

lemma proper_atOrdinary (i) : IsProper (S.atOrdinary.X i).π :=
  have := S.projective_atOrdinary i
  IsProjective.isProper _

lemma proper_atPt {A : Type} [CommRing A] [Algebra ℚ A] (x : A) (i) :
    IsProper ((S.atPt x).X i).π :=
  have := S.projective_atPt x i
  IsProjective.isProper _

lemma stiffOrd [StiffGeometry] {T : Type} [TopologicalSpace T] (f : C(T, (Sp S.R).pt ℂ)) :
    S.atOrdinary.Stiff (SFT.anOver _) f :=
  Cell.stiff_of_smooth _ _ S.proper_atOrdinary S.smooth_atOrdinary

lemma stiff [StiffGeometry] : S.atLine.Stiff (SFT.anOver _) S.planeLine := by
  apply S.atLine.stiff_of_smoothAt _ S.proper_atLine
  rintro i x ⟨z, e⟩
  apply (S.C.ncf.ncf i).smooth
  rw [← Scheme.pt.support_pt]
  change ((S.atLine.X i).π.pt x).support ∉ _
  rw [← e, planeLine_apply, Scheme.pt.support_pt]
  apply S.C.ord_regular

open Curves Metric

lemma exists_probe_direct [StiffGeometry] (z : S.base.plane) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {T : Type} [TopologicalSpace T] (f : C(T, S.base.plane)),
        (∀ t, dist (f t) z < δ) →
        ∀ (R : Type) [Ring R] (i : ℤ) (x : S.atLine.HB (S.planeLine z) R i),
          ∃ y : S.atLine.probeB (S.planeLine.comp f) R i,
            ∀ t, S.atLine.evB R i _ t rfl y = S.stiff.tr R i (direct z (f t)) x := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_U _).mem_nhds z.prop)
  refine ⟨δ, hδ, ?_⟩
  intro T _ f hf R _ i x
  let D := closedBall (z : ℂ) δ
  let z₀ : D := ⟨z, mem_closedBall_self hδ.le⟩
  let j := ContinuousMap.inclusion hsub
  have hd : Convex ℝ D := convex_closedBall ..
  let g : C(T, D) :=
    ⟨fun t => ⟨(f t : ℂ), (hf t).le⟩, f.continuous.subtype_val.subtype_mk _⟩
  obtain ⟨y, rfl⟩ := (S.stiff.bijective R i j z₀ (.convex hd z₀) rfl).2 x
  refine ⟨S.atLine.resB R i _ _ g (fun _ => rfl) y, fun t => ?_⟩
  erw [Cell.evB_resB]
  have p : πpath z₀ (g t) := segPath _ _ (hd.segment_subset z₀.prop (g t).prop)
  have := S.stiff.tr_map_ev R i j p y
  rw [map_inclusion_eq_direct hd hsub] at this
  exact this.symm

/-- A parametrization z = g(t) of the measuring plane through a chart,
on the region landing in the plane. -/
structure Param (c : S.Chart) (g : ℂ → ℂ) : Prop where
  pos {t} (ht : g t ∈ S.base.plane) : S.At c (g t) t
  continuous {t} (ht : g t ∈ S.base.plane) : ContinuousAt g t

lemma param_aff : S.Param S.C.aff id :=
  ⟨fun _ => rfl, fun _ => continuousAt_id⟩

lemma param_inv : S.Param S.C.inv (·⁻¹) where
  pos {t} ht := by simpa using S.at_inv (S.on_complex ⟨_, ht⟩)
  continuous {t} ht := continuousAt_inv₀ ((not_congr inv_eq_zero).mp (S.base.ne_zero ⟨_, ht⟩))

open TopologicalSpace Topology Filter Polynomial

/-- Factorization on a chart disk into measuring plane. -/
def Local (c : S.Chart) (g : ℂ → ℂ) (U : Opens ℂ) (f : C(U, S.base.plane)) : Prop :=
  ∀ t : U, (f t : ℂ) = g t ∧ S.At c (f t : ℂ) t

section
variable {S} {c : S.Chart} {g : ℂ → ℂ} {U : Opens ℂ} {f : C(U, S.base.plane)}

lemma Local.probe (h : S.Local c g U f) (t : U) :
    c.inc.pt (Sp.qDisk U t) = S.planeLine (f t) :=
  (h t).2.qLine

lemma Local.nz (h : S.Local c g U f) {t : ℂ} (ht : t ∈ U) :
    c.d.eval₂ (algebraMap ℚ ℂ) t ≠ 0 :=
  ((h ⟨t, ht⟩).2.isUnit (S.on_complex _)).ne_zero

lemma Local.toU (h : S.Local c g U f) (t : U) :
    toU S.base.poles (g t) = f t := by
  rw [← (h t).1, toU_coe]

lemma Param.exists_local (h : S.Param c g)
    {z : S.base.plane} {t : ℂ} (ht : g t = (z : ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (U : Opens ℂ) (f : C(U, S.base.plane)),
      t ∈ U ∧ S.Local c g U f ∧ ∀ w, dist (f w) z < δ := by
  have htg : Tendsto g (𝓝 t) (𝓝 (z : ℂ)) := ht ▸ h.continuous (ht.symm ▸ z.prop)
  obtain ⟨V, hV, ho, htV⟩ := _root_.mem_nhds_iff.mp (htg (inter_mem
    ((isOpen_U _).mem_nhds z.prop) (ball_mem_nhds _ hδ)))
  let U : Opens ℂ := ⟨V, ho⟩
  have hc : Continuous fun w : U => g w :=
    continuous_iff_continuousAt.mpr fun w =>
      (h.continuous (hV w.prop).1).comp continuous_subtype_val.continuousAt
  exact ⟨U, ⟨_, hc.subtype_mk fun w => (hV w.prop).1⟩, htV,
    fun w => ⟨rfl, h.pos (hV w.prop).1⟩, fun w => (hV w.prop).2⟩

end
end OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
