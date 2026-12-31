module

public import OAI.NumberTheory.Langlands.RankUL.WindowUL
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.ULExist
import OAI.NumberTheory.Langlands.ObsUL

/-! Window ultraproducts via observation ultraproducts. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RankUL
open Filter Topology

universe u
variable {C : Ac.{u}} {I : Type} {U : UFrame I} {S : I → RankPP C ℝ} {T : RankPP C ℝ}
  (Q : RankPP.UL U S T) (W : ∀ i, (S i).Window)

variable [RankQuotients.{u}]

theorem exists_window {c} (t : Tendsto (fun i => (W i).scale) U.f (𝓝 c)) :
    ∃ V, Nonempty (Q.WindowUL W V) := by
  have b : RankPP.Bdd U (fun i => (W i).dst) := by
    intro X
    have h := t.mul (Q.tendsto_len fun i => (⊤ : (S i).pred X))
    rw [Q.cls_top] at h
    refine ⟨c * T.len (⊤ : T.pred X) + 1,
      (h.eventually (gt_mem_nhds (lt_add_one _))).mono (fun i hi => ?_)⟩
    rw [← (W i).sp_top, (W i).len]
    exact hi.le
  obtain ⟨D,⟨R⟩⟩ := b.exists_ul
  refine ⟨{ dst := D, toObs := Obs.ul Q R (fun i => (W i).toObs) t },
    ⟨{ toRankUL := R, cls_sp := ?_, tendsto_scale := t }⟩⟩
  intro X p
  exact (Obs.ul_cls Q R (fun i => (W i).toObs) t p).symm


theorem total_window : ∃ V, ∀ {c}, Tendsto (fun i => (W i).scale) U.f (𝓝 c) →
    Nonempty (Q.WindowUL W V) := by
  by_cases h : ∃ c, Tendsto (fun i => (W i).scale) U.f (𝓝 c)
  · obtain ⟨_,t⟩ := h
    obtain ⟨V,v⟩ := Q.exists_window W t
    exact ⟨V, fun _ => v⟩
  · exact ⟨{ dst := T, toObs := Obs.id T }, fun t => (h ⟨_,t⟩).elim⟩

/-- Ultraproduct window as a total function; specification requires convergence. -/
def window : T.Window := (Q.total_window W).choose

def windowUL {c} (t : Tendsto (fun i => (W i).scale) U.f (𝓝 c)) :
    Q.WindowUL W (Q.window W) :=
  ((Q.total_window W).choose_spec t).some

theorem window_scale {c} (t : Tendsto (fun i => (W i).scale) U.f (𝓝 c)) :
    (Q.window W).scale = c :=
  tendsto_nhds_unique (Q.windowUL W t).tendsto_scale t

end OAI.NumberTheory.Langlands.RankUL
