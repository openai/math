module

public import OAI.NumberTheory.Langlands.Traffic
public import OAI.NumberTheory.Langlands.Book.Book
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Overlaps within a page
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {Ω ι : Type}

namespace Page

variable (p : Page Ω ι) (s t : Set ι)

theorem reach_read (x) :
    (p.read s).reach (p.read t) x = (p.part (s ∩ t)).cell x := by
  classical
  ext z
  simp only [Reading.reach, Set.mem_ofPred_eq, part_read, Partn.mem_cell, same_part]
  constructor
  · rintro ⟨_, h₁, h₂⟩ i ⟨hs, ht⟩
    exact (h₁ i hs).trans (h₂ i ht)
  · intro h
    obtain ⟨y, hy⟩ := p.enc.surjective (fun i => if i ∈ s then p.enc x i else p.enc z i)
    refine ⟨y, fun i hs => ?_, fun i ht => ?_⟩
    · simp [hy, hs]
    · rw [hy]
      dsimp only
      split
      · exact h i ⟨by assumption, ht⟩
      · rfl

theorem part_inter : p.part (s ∩ t) = p.part s ⊓ p.part t := by
  refine le_antisymm (le_inf (p.part_mono Set.inter_subset_left)
    (p.part_mono Set.inter_subset_right)) ?_
  intro x z h
  obtain ⟨y, h₁, h₂⟩ : z ∈ (p.read s).reach (p.read t) x := by rw [reach_read]; exact h
  rw [part_read] at h₁ h₂
  exact (h₁.mono inf_le_left).trans (h₂.mono inf_le_right)

variable [Finite Ω] [Nonempty Ω]

theorem traffic_read :
    (p.read s).traffic (p.read t) = (p.read (s ∩ t)).hidden - (p.read t).hidden := by
  obtain ⟨x, h⟩ := Reading.exists_traffic (p.read s) (p.read t)
  rw [h, eq_sub_iff_add_eq, ← Reading.logSize_reach, reach_read, ← part_read, Reading.logSize_cell]

theorem traffic_read_mass :
    (p.read s).traffic (p.read t) = (p.part t).mass - (p.part (s ∩ t)).mass := by
  rw [traffic_read, ← part_read, ← part_read]
  linarith only [(p.read t).mass_add_hidden, (p.read (s ∩ t)).mass_add_hidden]

variable [Fintype ι]

theorem mass_inter_union :
    (p.part (s ∩ t)).mass + (p.part (s ∪ t)).mass = (p.part s).mass + (p.part t).mass := by
  simp only [mass_part_indicator, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

theorem hidden_inter_union :
    (p.read (s ∩ t)).hidden + (p.read (s ∪ t)).hidden =
      (p.read s).hidden + (p.read t).hidden := by
  have h (u) := (p.read u).mass_add_hidden
  simp only [part_read] at h
  linarith only [h (s ∩ t), h (s ∪ t), h s, h t, mass_inter_union p s t]

theorem mass_compl : (p.part sᶜ).mass = (p.read s).hidden := by
  have h := mass_inter_union p s sᶜ
  rw [Set.inter_compl_self, Set.union_compl_self, part_empty, part_univ] at h
  unfold Partn.mass at h
  rw [Partn.count_bot, Partn.count_top, Nat.cast_one, Real.log_one, zero_add] at h
  have he := (p.read s).mass_add_hidden
  rw [part_read, h] at he
  exact (add_left_cancel he).symm

theorem hidden_compl : (p.read sᶜ).hidden = (p.part s).mass := by
  rw [← mass_compl, compl_compl]

end Page

variable [Finite Ω] [Nonempty Ω]

theorem Reading.energy_negPoint' (r : Reading Ω) : r.negPoint.energy = r.hidden := by
  rw [r.energy_negPoint, ← r.mass_add_hidden]
  ring

namespace Book
variable {X : Type*} [MetricSpace X] [Zero X] (B : Book Ω X)
    [Fintype ι] (p : Page Ω ι) (s t : Set ι)

theorem pairing_negPoint_read :
    pairing (B (p.read s).negPoint) (B (p.read t).point) =
      -(B.rate * (p.read s).traffic (p.read t)) := by
  rw [← Page.point_indicator_sub_one, ← Page.point_indicator, pairing_point,
    Page.dot_sub_left, Page.dot_indicator, Page.dot_comm _ 1, Page.dot_indicator_one,
    Page.traffic_read_mass]
  ring

theorem pairing_negPoint_read₂ :
    pairing (B (p.read s).negPoint) (B (p.read t).negPoint) =
      B.rate * (p.read (s ∪ t)).hidden := by
  rw [← Page.point_indicator_sub_one, ← Page.point_indicator_sub_one,
    pairing_point]
  simp only [Page.dot_sub_left, Page.dot_sub_right, Page.dot_indicator,
    Page.dot_one_one, Page.dot_indicator_one]
  rw [Page.dot_comm, Page.dot_indicator_one, ← (p.read (s ∪ t)).mass_add_hidden, Page.part_read]
  congr 1
  linarith only [p.mass_inter_union s t]

theorem dist_sq_read :
    dist (B (p.read s).point) (B (p.read t).point) ^ 2 =
      B.rate * (p.read s).toll (p.read t) := by
  rw [dist_sq_eq, dist_zero_sq, dist_zero_sq, Reading.energy_point, Reading.energy_point,
    pairing_read, Reading.toll, Page.traffic_read_mass, Page.traffic_read_mass, Page.part_read,
    Page.part_read, Set.inter_comm t s]
  ring

variable [CAT0Cone X]

theorem pairing_negPoint (r q : Reading Ω) :
    pairing (B r.negPoint) (B q.point) =
      pairing (B r.point) (B q.point) - B.rate * q.part.mass := by
  rw [Reading.negPoint, B.pairing_shift]
  obtain ⟨_, _, p', u, rfl⟩ := q.exists_page
  rw [← p'.point_const, ← Page.point_indicator, pairing_point]
  change _ + B.rate * p'.dot (-1) _ = _
  rw [Page.dot_neg_left, Page.dot_comm, Page.dot_indicator_one, Page.part_read]
  ring

theorem pairing_negPoint₂ (r q : Reading Ω) :
    pairing (B r.negPoint) (B q.negPoint) =
      pairing (B r.negPoint) (B q.point) + B.rate * r.hidden := by
  rw [pairing_comm, Reading.negPoint, B.pairing_shift, pairing_comm (B q.point)]
  obtain ⟨_, _, p', u, rfl⟩ := r.exists_page
  rw [← p'.point_const, ← Page.point_indicator_sub_one, pairing_point]
  change _ + B.rate * p'.dot (-1) _ = _
  rw [Page.dot_neg_left, Page.dot_comm, Page.dot_sub_left, Page.dot_indicator_one,
    Page.dot_one_one, ← (p'.read u).mass_add_hidden, Page.part_read]
  ring

omit [Nonempty Ω] in
theorem coneAdd_read :
    coneAdd (B (p.read s).point) (B (p.read t).point) =
      coneAdd (B (p.read (s ∩ t)).point) (B (p.read (s ∪ t)).point) := by
  simp only [← Page.point_indicator, ← map_point_add]
  congr 2
  ext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

end Book
end OAI.NumberTheory.Langlands
