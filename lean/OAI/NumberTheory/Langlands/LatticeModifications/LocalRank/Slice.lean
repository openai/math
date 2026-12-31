module

public import OAI.NumberTheory.Langlands.Jordan.Subdivision
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Subdivide finitely many Jordan masks for a lower bound

Given any requested small diameter, we get a finite set of indices.
With those indices we can approximate the masks from inside with
separated submasks. The separation *margin* can depend on the
requested accuracy but the index set cannot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
open Filter Set MeasureTheory
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} [μ.Regular] [SFinite μ]
    {ι : Type} [Fintype ι]

omit [μ.Regular] in
lemma fine (s : Jordan μ) {H : Set G} (hH : H ∈ 𝓝 1) :
    ∃ p : Finpartition s, ∀ t ∈ p.parts, ∀ x ∈ t, ∀ y ∈ t, x⁻¹*y ∈ H := by
  have (x : G) : (fun z : G × G => z.1⁻¹ * z.2) ⁻¹' H ∈ 𝓝 (x,x) :=
    (continuous_fst.inv.mul continuous_snd).continuousAt (by simpa using hH)
  choose u hu v hv h using fun x => mem_nhds_prod_iff.mp (this x)
  obtain ⟨p,hp⟩ := (s.eventually_small (fun x => u x ∩ v x)
    (fun x _ => inter_mem (hu x) (hv x))).exists
  refine ⟨p, fun t ht x hx y hy => ?_⟩
  obtain ⟨z,-,hz⟩ := hp _ ht
  exact h z (a := (x,y)) ⟨(hz (subset_closure hx)).1,(hz (subset_closure hy)).2⟩

lemma trim_mask (s : Jordan μ) {c : ℝ} (hc : c < 1) :
    ∃ t : Jordan μ, c * μ.real s ≤ μ.real t ∧
      ∀ᶠ w in 𝓝 1, ∀ x ∈ t, x*w ∈ interior (s : Set G) := by
  rcases le_or_gt (c * μ.real s) 0 with h | h
  · exact ⟨⊥, h.trans measureReal_nonneg, by simp⟩
  have hpos : 0 < μ.real s := (pos_and_pos_or_neg_and_neg_of_mul_pos h).resolve_right
    (fun H => H.2.not_ge measureReal_nonneg) |>.2
  have hlt : ENNReal.ofReal (c * μ.real s) < μ (interior (s : Set G)) := by
    rw [measure_interior_of_null_frontier s.isJordan.null,
      ENNReal.ofReal_lt_iff_lt_toReal h.le s.finite]
    exact mul_lt_of_lt_one_left hpos hc
  obtain ⟨K, hs, hk, hm⟩ := isOpen_interior.exists_lt_isCompact hlt
  obtain ⟨t, -, hkt, ht⟩ := Jordan.exists_between μ hk isOpen_interior hs
  refine ⟨t, ((ENNReal.ofReal_lt_iff_lt_toReal h.le t.finite).mp
    (hm.trans_le (measure_mono hkt))).le, ?_⟩
  obtain ⟨u, v, -, hv, hu, hv1, hmul⟩ :=
    generalized_tube_lemma t.isJordan.compact (isCompact_singleton (x := (1 : G)))
      ((isOpen_interior (s := (s : Set G))).preimage continuous_mul) (by
        rintro ⟨x,w⟩ ⟨hx, (rfl : w = 1)⟩
        simpa using ht hx)
  filter_upwards [hv.mem_nhds (singleton_subset_iff.mp hv1)] with w hw x hx
  exact hmul (a := (x,w)) ⟨hu (subset_closure hx), hw⟩

lemma subdivision (s : ι → Jordan μ) {H : Set G} (hH : H ∈ 𝓝 1) :
    ∃ (τ : Type) (_ : Fintype τ) (parent : τ → ι), ∀ {c : ℝ}, c < 1 →
      ∃ t : τ → Jordan μ, ∃ V ∈ 𝓝 (1 : G),
      (c * ∑ i, μ.real (s i)) ≤ ∑ a, μ.real (t a) ∧
      (∀ a, ∀ x ∈ t a, ∀ y ∈ t a, x⁻¹*y ∈ H) ∧
      (∀ a, ∀ x ∈ t a, ∀ w ∈ V, x*w ∈ interior (s (parent a) : Set G)) ∧
      (∀ a b, parent a = parent b → ∀ x ∈ t a, ∀ w ∈ V, x*w ∈ t b → a = b) := by
  choose p hp using fun i => fine (s i) hH
  let τ := (i : ι) × (p i).parts
  refine ⟨τ, inferInstance, Sigma.fst, ?_⟩
  intro c hc
  choose t ht h using fun a : τ => trim_mask a.2.val hc
  let V := {w : G | ∀ a, ∀ x ∈ t a, x*w ∈ interior (a.2.val : Set G)}
  have hv : V ∈ 𝓝 (1 : G) := eventually_all.mpr h
  have v1 : 1 ∈ V := mem_of_mem_nhds hv
  have sub (a) : t a ≤ a.2.val := by
    intro x hx
    exact interior_subset (by simpa using v1 a x hx)
  refine ⟨t, V, hv, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (Finset.sum_le_sum (fun a _ => ht a))
    rw [← Finset.mul_sum, Fintype.sum_sigma]
    refine le_of_eq (congrArg (c * ·) (Finset.sum_congr rfl (fun i _ => ?_)))
    exact ((p i).parts.sum_attach (fun x => μ.real x)).trans
      ((Jordan.maskAdd_real μ).sum_parts (p i)) |>.symm
  · exact fun a x hx y hy => hp _ _ a.2.2 x (sub a hx) y (sub a hy)
  · exact fun a x hx _ hw => interior_mono ((p _).le a.2.2) (hw a x hx)
  · rintro ⟨i,a⟩ ⟨j,b⟩ (rfl : i = j) x hx w hw hxw
    congr 1
    ext : 1
    by_contra h
    exact Set.disjoint_left.mp (Jordan.disjoint.mp ((p _).disjoint a.2 b.2 h))
      (interior_subset (hw _ x hx)) (sub _ hxw)

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
