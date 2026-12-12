module

public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-! # Analytic charts for strict normal crossings -/

open CategoryTheory Set Filter Topology
open OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry.Scheme.Hom.SNCAt

local notation "AChart" => OAI.NumberTheory.Transcendence.Analytic.Chart

variable {X Y S : Scheme.{0}} {f : X ⟶ Y} {π : X ⟶ S} {ρ : Y ⟶ S}
    {s : S.pt ℂ} {y : Y.pt ℂ} {ι : Type} {D : ι → X.IdealSheafData}

public lemma exists_eval {x : X.pt ℂ} (h : f.SNCAt x.support D) :
    ∃ z : active x.support D → X.Raw,
      f.Coord x.support (fun i ↦ z i x.support) ∧ (∀ i, X.RegAt x.support (z i)) ∧
      ∀ᶠ p in 𝓝 x, ∀ i, p.support ∈ (D i).support ↔
        ∃ h : x.support ∈ (D i).support, p.eval (z ⟨i, h⟩) = 0 := by
  obtain ⟨z, hz⟩ := h.exists_raw
  refine ⟨z, hz.self_of_nhds.1, fun i ↦ (hz.self_of_nhds.2.1 i).1, ?_⟩
  filter_upwards [(pt.continuous_support.tendsto x).eventually hz]
  intro p hp i
  have eq (j : active x.support D) :
      p.support ∈ (D j).support ↔ p.eval (z j) = 0 := by
    rw [(D j).mem_support_iff_stalk_ne_top, (hp.2.1 j).2, Ne, Ideal.span_singleton_eq_top,
      ← p.eval_ne_zero_iff, not_ne_iff]
  exact ⟨fun hi ↦ ⟨hp.2.2 i hi, (eq ⟨i, _⟩).mp hi⟩,
    fun ⟨hi, hj⟩ ↦ (eq ⟨i, hi⟩).mpr hj⟩

/-- Chart compatible with the projection and exhibiting all components as
coordinate planes (or absent). -/
public lemma exists_ptChart {x : X.pt ℂ} (h : f.SNCAt x.support D) :
    ∃ (n : ℕ) (e : AChart (X.pt ℂ) (Y.pt ℂ × (active x.support D → ℂ) × Cn n)),
      x ∈ e.source ∧ (∀ p, (e p).1 = f.pt p) ∧
      ∀ p ∈ e.source, ∀ i, p.support ∈ (D i).support ↔
        ∃ h : x.support ∈ (D i).support, (e p).2.1 ⟨i, h⟩ = 0 := by
  obtain ⟨z, hc, hr, hs⟩ := h.exists_eval
  obtain ⟨n, e, hx, he⟩ := hc.exists_ptChart z hr
  obtain ⟨s, hs', op, hxs⟩ := mem_nhds_iff.mp hs
  refine ⟨n, e.restr s, ?_, fun p ↦ (he p).1, ?_⟩
  · simpa [op.interior_eq] using And.intro hx hxs
  · simp only [RegChart.restr_source, RegChart.coe_restr]
    intro p hp i
    simpa only [(he p).2] using hs' (interior_subset hp.2) i

public lemma exists_anOverChart {x : π.An s} (h : f.SNCAt x.val.support D)
    (w : f ≫ ρ = π) :
    ∃ (n : ℕ) (e : AChart (π.An s) (ρ.An s × (active x.val.support D → ℂ) × Cn n)),
      x ∈ e.source ∧ (∀ p, (e p).1 = f.an w p) ∧
      ∀ p ∈ e.source, ∀ i, p.val.support ∈ (D i).support ↔
        ∃ h : x.val.support ∈ (D i).support, (e p).2.1 ⟨i, h⟩ = 0 := by
  obtain ⟨z, hc, hr, hs⟩ := h.exists_eval
  obtain ⟨n, e, hx, he⟩ := hc.exists_anOverChart (x := x) z hr w
  obtain ⟨t, ht, op, hxt⟩ := mem_nhds_iff.mp ((continuous_subtype_val.tendsto x).eventually hs)
  refine ⟨n, e.restr t, ?_, fun p ↦ (he p).1, ?_⟩
  · simpa [op.interior_eq] using And.intro hx hxt
  · simp only [RegChart.restr_source, RegChart.coe_restr]
    intro p hp i
    simpa only [(he p).2] using ht (interior_subset hp.2) i

public lemma exists_anChart {x : f.An y} (h : f.SNCAt x.val.support D) :
    ∃ (n : ℕ) (e : AChart (f.An y) ((active x.val.support D → ℂ) × Cn n)),
      x ∈ e.source ∧
      ∀ p ∈ e.source, ∀ i, p.val.support ∈ (D i).support ↔
        ∃ h : x.val.support ∈ (D i).support, (e p).1 ⟨i, h⟩ = 0 := by
  obtain ⟨z, hc, hr, hs⟩ := h.exists_eval
  obtain ⟨n, e, hx, he⟩ := hc.exists_anChart (x := x) z hr
  obtain ⟨t, ht, op, hxt⟩ := mem_nhds_iff.mp ((continuous_subtype_val.tendsto x).eventually hs)
  refine ⟨n, e.restr t, ?_, ?_⟩
  · simpa [op.interior_eq] using And.intro hx hxt
  · simp only [RegChart.restr_source, RegChart.coe_restr]
    intro p hp i
    simpa only [he p] using ht (interior_subset hp.2) i

end AlgebraicGeometry.Scheme.Hom.SNCAt
