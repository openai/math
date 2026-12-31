module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.BalanceBasic
import Mathlib.Algebra.BigOperators.Field

/-!
# Refinement of meshes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed

open Finset

variable {L ι κ : Type*}

section

variable [Fintype ι] (Q : Meshed L ι)

/-- All endpoints of mesh cells. -/
def ends : Finset ℝ := univ.biUnion fun i => (Q.cell i).endpoints

theorem mem_ends {t : ℝ} : t ∈ Q.ends ↔ ∃ i, t ∈ (Q.cell i).endpoints := by
  simp only [ends, mem_biUnion, mem_univ, true_and]

theorem endpoints_subset_ends (i : ι) : (Q.cell i).endpoints ⊆ Q.ends :=
  fun _ h => (Q.mem_ends).mpr ⟨i, h⟩

theorem card_ends : Q.ends.card ≤ 2 * Nat.card ι := by
  calc
    _ ≤ ∑ i, (Q.cell i).endpoints.card := card_biUnion_le
    _ ≤ ∑ _ : ι, 2 := sum_le_sum fun i _ => (Q.cell i).card_endpoints
    _ = _ := by
      rw [sum_const, card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

variable {Q}

theorem Good.clear (h : Q.Good) {t : ℝ} (ht : t ∈ Q.ends) : Q.Clear t := by
  obtain ⟨j, hj⟩ := Q.mem_ends.mp ht
  exact fun i => h.partition.clear i j hj

end

variable (Q : Meshed L ι) (U : Meshed L κ)

/-- Mesh refinement on the same side. -/
structure Refines (p : Q.Vert → U.Vert) : Prop where
  good : Q.Good
  parent : U.Good
  side : Q.toSide = U.toSide
  le (z) : Q.seg z ≤ U.seg (p z)
  label (z) : Q.label z = U.label (p z)

variable {Q U}

theorem Good.refines_of_clear [Fintype κ] (h : Q.Good) (g : U.Good)
    (he : Q.toSide = U.toSide) (hc : ∀ t ∈ U.ends, Q.Clear t) :
    ∃ p, Q.Refines U p := by
  have k (z : Q.Vert) : ∃ u, Q.seg z ≤ U.seg u ∧ Q.label z = U.label u := by
    have hz := (h.seg_pos z).lo_mem
    have hm : (Q.seg z).lo ∈ U.I := by
      rw [← he]
      exact Seg.mem_mono (h.seg_le z) hz
    have hl : Q.label z ∈ U.S := by
      rw [← he]
      exact Q.label_mem _
    obtain ⟨u, hu, heq⟩ := g.cover hm hl
    exact ⟨u, Seg.Hit.le_of_clear ⟨_, hz, hu⟩
      (fun t ht => hc t (U.endpoints_subset_ends u.1 ht) z.1), heq.symm⟩
  choose p hp hl using k
  exact ⟨p, h, g, he, hp, hl⟩

namespace Refines

variable {p : Q.Vert → U.Vert}

theorem refl (h : Q.Good) : Q.Refines Q id := ⟨h, h, rfl, fun _ => le_rfl, fun _ => rfl⟩

variable (h : Q.Refines U p)
include h

theorem trans {ν : Type*} {V : Meshed L ν} {q : U.Vert → V.Vert} (g : U.Refines V q) :
    Q.Refines V (q ∘ p) :=
  ⟨h.good, g.parent, h.side.trans g.side, fun z => (h.le z).trans (g.le _),
   fun z => (h.label z).trans (g.label _)⟩

theorem eq_of_hit {z : Q.Vert} {u : U.Vert}
    (hhit : (Q.seg z).Hit (U.seg u)) (hl : Q.label z = U.label u) :
    p z = u :=
  h.parent.unique (hhit.mono (h.le _) le_rfl) ((h.label z).symm.trans hl)

theorem cover {u : U.Vert} {s : ℝ} (hs : s ∈ U.seg u) :
    ∃ z, p z = u ∧ s ∈ Q.seg z := by
  have hm : s ∈ Q.I := by
    rw [h.side]
    exact Seg.mem_mono (h.parent.seg_le _) hs
  have hl : U.label u ∈ Q.S := by
    rw [h.side]
    exact U.label_mem u
  obtain ⟨z, hz, he⟩ := h.good.cover hm hl
  exact ⟨z, h.eq_of_hit ⟨_, hz, hs⟩ he, hz⟩

theorem fiber (u : U.Vert) :
    (U.seg u).Partition fun z : {z // p z = u} => Q.seg z where
  pos z := h.good.seg_pos z
  le z := (h.le z).trans (le_of_eq (congrArg U.seg z.property))
  cover hs :=
    let ⟨z, e, hz⟩ := h.cover hs
    ⟨⟨z, e⟩, hz⟩
  unique {a b} hh := by
    refine Subtype.ext (h.good.unique hh ?_)
    rw [h.label, h.label, a.property, b.property]

theorem surjective : Function.Surjective p := fun u =>
  let ⟨z, e, _⟩ := h.cover (h.parent.seg_pos u).lo_mem
  ⟨z, e⟩

theorem cell_le (i : ι) : ∃ j, Q.cell i ≤ U.cell j :=
  let ⟨g, hg⟩ := h.good.labels
  ⟨_, h.le (i, ⟨g, hg⟩)⟩

theorem clear {t : ℝ} (g : U.Clear t) : Q.Clear t := fun i =>
  let ⟨j, hj⟩ := h.cell_le i
  (g j).mono hj

theorem fine {η : ℝ} (g : U.Fine η) : Q.Fine η := fun i =>
  let ⟨j, hj⟩ := h.cell_le i
  (Seg.span_mono hj).trans (g j)

variable [Fintype ι]

theorem lowMass (v : ℝ) : groupSum p (Q.lowMass v) = U.lowMass v := by
  classical
  funext u
  rw [groupSum_eq_sum_subtype]
  unfold Meshed.lowMass
  rw [← sum_div, ← mul_sum, ← sum_div, (h.fiber u).sum_cost (h.parent.seg_pos u), h.side]

theorem highMass (v : ℝ) : groupSum p (Q.highMass v) = U.highMass v := by
  classical
  funext u
  rw [groupSum_eq_sum_subtype]
  unfold Meshed.highMass
  rw [← sum_div, ← mul_sum, ← sum_div, (h.fiber u).sum_span (h.parent.seg_pos u), h.side]

theorem cost (w : ℝ) : groupSum p (Q.cost w) = U.cost w := by
  classical
  funext u
  rw [groupSum_eq_sum_subtype]
  unfold Meshed.cost
  rw [← sum_div, ← mul_sum, (h.fiber u).sum_cost (h.parent.seg_pos u)]

theorem breadth (w : ℝ) : groupSum p (Q.breadth w) = U.breadth w := by
  classical
  funext u
  rw [groupSum_eq_sum_subtype]
  unfold Meshed.breadth
  rw [← sum_div, ← mul_sum, (h.fiber u).sum_span (h.parent.seg_pos u)]

end Refines
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed
