module

public import OAI.NumberTheory.Langlands.LMS.LimitAPI
public import OAI.NumberTheory.Langlands.LMS.CompletionAPI
import OAI.NumberTheory.Langlands.LMS.LimitExists
import OAI.NumberTheory.Langlands.BT.Limit
import OAI.NumberTheory.Langlands.LMS.Subsystem

/-!
# Existence of completions

Embed into a countably incomplete ultrapower and close the image.
-/

namespace OAI.NumberTheory.Langlands.LMS
open Filter

universe v
variable {C : Ac.{v}} [Tensor C] [Rows C] {t : Bool} {S : LMS C t} {T : LMS C}

/-- Diagonal embedding into a constant limit. -/
public theorem Limit.exists_diagonal {ι : Type*} {u : Ultrafilter ι}
    (L : Limit u (fun _ => S) T) :
    ∃ e : S.Embedding T, ∀ {A} (x : S A), (L.row A).Strong (fun _ => x) (e x) := by
  have step (A) (x : S A) : ∃ y, (L.row A).Strong (fun _ => x) y := by
    obtain ⟨y, hy⟩ := ((L.row A).rep_iff (fun _ => x)).mpr ⟨_, .of_forall fun _ => le_rfl⟩
    refine ⟨y, hy, hy.bounded, fun ε hε => ?_⟩
    obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop 0).and
      ((tendsto_tail₂ x 0).eventually (gt_mem_nhds hε))).exists
    exact ⟨t, ht, .of_forall fun _ => h⟩
  choose f hf using step
  have h {A} (x : S A) := (hf _ x).rep
  exact ⟨{
    toFun := f _
    dist_map x y := tendsto_nhds_unique ((hf _ x).tendsto_dist (hf _ y)) tendsto_const_nhds
    map_zero _ := (h _).unique (L.row _).rep_zero
    map_act e x := (h _).unique (L.rep_act (h x) e)
    map_shift x t := (h _).unique ((L.row _).rep_shift (h x) t)
    map_sum g x y := (h _).unique (L.rep_sum (h x) (h y) g)
    map_mul x y := (h _).unique (L.rep_mul (h x) (h y))
  }, fun x => hf _ x⟩

public theorem completionTheory : CompletionTheory.{v} where
  exists_completion S := by
    let u : Ultrafilter (ULift.{v} ℕ) := Ultrafilter.map ULift.up (Ultrafilter.of atTop)
    have hu : Tendsto (@ULift.down.{v} ℕ) u atTop := by
      unfold u
      rw [Ultrafilter.coe_map, tendsto_map'_iff]
      exact tendsto_id.mono_left (Ultrafilter.of_le _)
    obtain ⟨T, ⟨L⟩⟩ := exists_limit u (fun _ => S) (.inr ⟨_, hu⟩)
    obtain ⟨e, -⟩ := L.exists_diagonal
    exact ⟨e.completion⟩

end OAI.NumberTheory.Langlands.LMS
