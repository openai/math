module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TestsTilt
public import OAI.NumberTheory.Langlands.WireSys.MetricClosure
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.WireSys.Order

/-!
# Optimization in directed unions and closures
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.Sub

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]

theorem optimized_iff (U : R.wires.Sub) :
    U.Optimized ↔ ∀ X, (R.ofN X).TestsTilt {p | U.mem (X := X) p} := by
  constructor
  · intro h X J hJ x r p hp
    obtain ⟨I, rfl⟩ : ∃ I : CutTilt (U.sys.pred X), J = U.arithModel.tilt I := by
      clear hp
      induction J with
      | nil => exact ⟨[], rfl⟩
      | cons a J ih =>
        obtain ⟨I, rfl⟩ := ih (fun a ha => hJ a (.tail _ ha))
        exact ⟨(a.1, ⟨a.2, hJ a (.head _)⟩)::I, rfl⟩
    obtain ⟨q, hq⟩ := h.exists_gt I x p hp
    exact ⟨_, U.incl_mem q, hq⟩
  · intro h X J x
    refine le_antisymm ?_ (U.arithModel.tiltSup_le J x)
    rw [U.arithModel.tiltSup_eq]
    apply iSup_le
    intro p
    by_contra! hp
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real hp
    obtain ⟨q, hq, hq'⟩ := h X (J := U.arithModel.tilt J) (by
      intro a ha; obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact U.incl_mem b.2) hr'
    exact hr.asymm (lt_iSup_iff.mpr ⟨⟨q, hq⟩, hq'⟩)

theorem optimized_iSup {ι : Type*} [Nonempty ι] {U : ι → R.wires.Sub}
    (hd : Directed (· ≤ ·) U) (h : ∀ i, (U i).Optimized) :
    (⨆ i, U i).Optimized := by
  rw [optimized_iff]
  intro X J hJ x r p hp
  obtain ⟨i, hi⟩ : ∃ i, J.Uses (fun q => (U i).mem (X := X) q) := by
    clear hp
    induction J with
    | nil => exact ⟨Classical.ofNonempty, fun _ h => by cases h⟩
    | cons a J ih =>
      obtain ⟨i, hi⟩ := ih (fun a ha => hJ a (.tail _ ha))
      obtain ⟨j, hj⟩ := (mem_iSup_of_directed hd).mp (hJ a (.head _))
      obtain ⟨k, hki, hkj⟩ := hd i j
      refine ⟨k, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hkj hj
      · exact hki (hi b hb)
  obtain ⟨q, hq, hq'⟩ := (optimized_iff _).mp (h i) X hi hp
  exact ⟨q, le_iSup U i hq, hq'⟩

variable {U : R.wires.Sub}

theorem optimized_metricClosure (h : U.Optimized) :
    U.metricClosure.Optimized := by
  rw [optimized_iff] at *
  exact fun X => Bundle.TestsTilt.closure (s := {p | U.mem (X := X) p}) (h X)

theorem regular_of_optimized [R.Coherent] [R.IsDense] (h : U.Optimized)
    (hc : U.sys.Complete) : U.Regular where
  coherent := inferInstanceAs R.Coherent
  complete := hc
  dense X := by
    let : U.arithModel.R.Coherent := inferInstanceAs R.Coherent
    exact h.dense fun p => (R.ofN X).visible_of_dense _
  optimized := h

theorem regular_closure [R.Coherent] [R.IsDense] (h : U.Optimized) :
    U.metricClosure.Regular :=
  regular_of_optimized (optimized_metricClosure h) U.metricClosed_metricClosure.complete

end OAI.NumberTheory.Langlands.WireSys.Sub
