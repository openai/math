module

public import OAI.Analysis.Langlands.Square.Measure

/-!
# Angular regions

Square faces and closed sectors (W3). We also allow any measurable
region convex on each face for MT6.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square Set

def face (i : Face) : Set Angle := {i} ×ˢ Icc (-1) 1

lemma mem_face {a : Angle} {i : Face} :
    a ∈ face i ↔ a.1 = i ∧ a ∈ arc :=
  ⟨fun h => ⟨h.1,trivial,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

lemma face_subset_arc (i : Face) : face i ⊆ arc :=
  fun _ h => (mem_face.mp h).2

/-- Measurable and convex on each face. -/
structure Region (s : Set Angle) : Prop where
  meas : MeasurableSet s
  conn (i : Face) : Set.OrdConnected (Icc (-1) 1 ∩ {x | (i,x) ∈ s})

lemma Region.prod (t : Set Face) {I : Set ℝ} (h : I.OrdConnected) :
    Region (t ×ˢ I) := by
  refine ⟨(Set.to_countable t).measurableSet.prod h.measurableSet, fun i => ?_⟩
  refine ordConnected_Icc.inter ?_
  exact ⟨fun _ hx _ hy _ hz => ⟨hx.1,h.out hx.2 hy.2 hz⟩⟩

lemma region_univ : Region univ := by
  refine ⟨MeasurableSet.univ, fun _ => ordConnected_Icc.inter ?_⟩
  exact ordConnected_univ

lemma region_arc : Region arc := Region.prod univ ordConnected_Icc

/-- A closed nonempty interval of the i-th face. -/
def Sector (i : Face) (s : Set Angle) : Prop :=
  ∃ a b : ℝ, -1 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ s = {i} ×ˢ Icc a b

lemma sector_face (i : Face) : Sector i (face i) :=
  ⟨-1,1,le_rfl, by norm_num,le_rfl,rfl⟩

namespace Sector

variable {i : Face} {s : Set Angle}

lemma subset (h : Sector i s) : s ⊆ face i := by
  obtain ⟨_, _, ha, -, hb, rfl⟩ := h
  exact fun _ hx => ⟨hx.1, Icc_subset_Icc ha hb hx.2⟩

lemma region (h : Sector i s) : Region s := by
  obtain ⟨_, _, -, -, -, rfl⟩ := h
  exact Region.prod _ ordConnected_Icc

lemma nonempty (h : Sector i s) : s.Nonempty := by
  obtain ⟨_, _, -, hab, -, rfl⟩ := h
  exact (singleton_nonempty _).prod (nonempty_Icc.mpr hab)

lemma isCompact (h : Sector i s) : IsCompact s := by
  obtain ⟨_, _, -, -, -, rfl⟩ := h
  exact isCompact_singleton.prod isCompact_Icc

lemma isClosed (h : Sector i s) : IsClosed s := h.isCompact.isClosed
lemma meas (h : Sector i s) : MeasurableSet s := h.region.meas

end Sector

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
