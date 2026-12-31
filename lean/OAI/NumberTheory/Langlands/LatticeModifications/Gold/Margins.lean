module

public import Mathlib.MeasureTheory.Measure.Regular
public import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-! # Trimming a binary mask partition -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

variable {H : Type*} [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H]
  [MeasurableSpace H] [OpensMeasurableSpace H] {ν : Measure H}
  [ν.Regular] [SFinite ν]

def Margin (p c : Jordan ν) := closure (p : Set H) ⊆ interior (c : Set H)

omit [T2Space H] [LocallyCompactSpace H] [OpensMeasurableSpace H] [ν.Regular] [SFinite ν] in
lemma Margin.le {p c : Jordan ν} (h : Margin p c) : p ≤ c :=
  fun _ hx ↦ interior_subset (h (subset_closure hx))

omit [ν.Regular] in
lemma exists_margin (c : Jordan ν) {W : Set H} (hW : IsOpen W) (bd : frontier (c : Set H) ⊆ W) :
    ∃ p, Margin p c ∧ (c : Set H) \ W ⊆ p := by
  obtain ⟨p, -, hp, hm⟩ := Jordan.exists_between ν (c.isJordan.compact.diff hW)
    (V := interior (c : Set H)) isOpen_interior
    (fun _ hx ↦ by_contra fun hi ↦ hx.2 (bd ⟨hx.1, hi⟩))
  exact ⟨p, hm, fun _ hx ↦ hp ⟨subset_closure hx.1, hx.2⟩⟩

lemma exists_margins (Ω c : Jordan ν) {ε : ℝ} (he : 0 < ε) :
    ∃ p q, Margin p c ∧ Margin q (Ω \ c) ∧ ν.real ((Ω \ (p ⊔ q) : Jordan ν) : Set H) ≤ ε := by
  let d := Ω \ c
  obtain ⟨W, bd, hW, h⟩ := Set.exists_isOpen_lt_of_lt (μ := ν)
    (frontier (c : Set H) ∪ frontier (d : Set H)) (ENNReal.ofReal ε)
    (by rw [measure_union_null c.isJordan.null d.isJordan.null]; exact ENNReal.ofReal_pos.mpr he)
  obtain ⟨p,hp,hcp⟩ := exists_margin c hW (fun _ hx ↦ bd (.inl hx))
  obtain ⟨q,hq,hdq⟩ := exists_margin d hW (fun _ hx ↦ bd (.inr hx))
  refine ⟨p,q,hp,hq, ENNReal.toReal_le_of_le_ofReal he.le ((measure_mono ?_).trans h.le)⟩
  intro x hx
  by_contra hn
  apply hx.2
  by_cases hm : x ∈ c
  · exact .inl (hcp ⟨hm,hn⟩)
  · exact .inr (hdq ⟨⟨hx.1,hm⟩,hn⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
