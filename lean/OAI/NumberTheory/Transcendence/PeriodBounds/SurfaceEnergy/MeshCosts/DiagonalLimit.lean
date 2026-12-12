module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FixedTarget
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FormPreservation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceStability
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UniformUltralimits
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CompositionBounds

/-!
# Diagonal

Includes adaptation of diagonal W-map from Schanuel.StateLimit
(varying basepoints; any Ultrafilter).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v

variable {κ : Type u} {X : Type v} [MetricSpace X] {U : Ultrafilter κ} {o : κ → X}

lemma diag_lim {e : X → UL U o} (he : ∀ x, UL.Lim (fun _ => x) (e x))
    {s : κ → X} {x} (h : Tendsto s U (𝓝 x)) : UL.Lim s (e x) := by
  refine (he x).congr_dist ?_
  simpa using (tendsto_const_nhds (x := x)).dist h

theorem Steady.of_prerequisites [SweepEstimates.{u,v}] [Sealed.{v,max u v}] [Scale.{v,max u v}] :
    Steady.{u,v} where
  diagonal {κ X} _ _ _ _ _ _ _ {U o} ho _ hU := by
    obtain ⟨p,hp⟩ := ho
    have n (x : X) : UL.Near U (fun _ => x) o :=
      (show UL.Near U (fun _ => x) (fun _ => p) from ⟨_,.of_forall (fun _ => le_rfl)⟩).trans hp
    choose e he using fun x => (n x).lim
    have hi : Isometry e := .of_dist_eq fun x y =>
      tendsto_nhds_unique ((he x).dist (he y)) tendsto_const_nhds
    refine ⟨e,he,hi,⟨hi.continuous,?_⟩,?_⟩
    · intro a b hab
      refine (he _).unique (hU (u := fun _ => a) ?_)
      intro s t ht
      rw [← hab]
      exact diag_lim he ((a.continuous.tendsto t).comp ht)
    · intro B D hB hD h
      have := (SweepEstimates.up U o).complete
      refine (Sealed.criterion hB.toLocal hD.toLocal hi).mpr ?_
      intro f L hf
      have t : Tow (fun _ => f) (e ∘ f) := ⟨⟨L,.of_forall fun _ => hf⟩,fun _ _ => he _⟩
      exact tendsto_nhds_unique
        (h.total t good_one (by rw [energy_post hi]; exact tendsto_const_nhds))
        tendsto_const_nhds

theorem Still.of_prerequisites [SweepEstimates.{u,v}] [Flame.{u,v}] [Steady.{u,v}] [Scale.{v,max u v}] :
    Still.{u,v} where
  lsc {κ X} _ _ _ _ _ _ _ {B} hB _ _ M {g} hg _ {A L} hL {f} hf _ hr := by
    refine mem_iff_ultrafilter.mpr fun U hU => ?_
    obtain ⟨p⟩ := ‹Nonempty X›
    let o : κ → X := fun _ => p
    obtain ⟨_,hu⟩ := (SweepEstimates.up U o).agrees
    obtain ⟨D,hD,burn,-⟩ := Flame.light (fun _ => hB) hu
    obtain ⟨e,he,hi,-,hom⟩ := Steady.diagonal ⟨p,.refl _⟩ hu
    have aL := hL.filter_mono hU
    have t : Ends A (fun j => e ∘ f j) :=
      ⟨⟨L,aL⟩,fun j z hz => diag_lim he ((hf j z hz).mono_left hU)⟩
    obtain ⟨K,k⟩ := t.faceLip
    have ff : FaceLip K f := by
      intro j x hx y hy
      rw [← hi.edist_eq]
      exact k j hx hy
    obtain ⟨r,le,lim⟩ := burn.lsc M hg t
    rw [meshJ_post hi (hom hB hD burn.smolders) M g ff] at le
    exact lim.eventually_const_lt (hr.trans_le le)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
