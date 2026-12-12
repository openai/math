module

public import OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionalLocus
import OAI.NumberTheory.Vojta.Unbounded.RamificationMean
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The two inputs on each curve

We will prove a per-curve criterion: an estimate on each good curve,
and fixed-field forcing on each bad curve ("bad" = satisfies one of
the tests of C). Following the surface argument in Main, these inputs
allow us to start with *some* exceptional equation and extract exactly
the necessary curves.

First, consequences of the criterion alone.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open MvPolynomial

public section

structure Criterion (c : ℝ) : Prop where
  good (s : Curve) : ¬ Box c s → Estimate c (locus s.poly)
  forced (s : Curve) : Box c s → Forced c s

variable {c : ℝ}

namespace Estimate

lemma subset {S T} (e : Estimate c T) (h : S ⊆ T) : Estimate c S := by
  intro u hu
  obtain ⟨C, e⟩ := e u hu
  exact ⟨C, fun E _ x hx hx' => e E x hx (h hx')⟩

lemma empty : Estimate c ∅ := by
  intro _ _
  exact ⟨0, fun _ _ _ _ hx => hx.elim⟩

lemma union {S T} (e : Estimate c S) (e' : Estimate c T) : Estimate c (S ∪ T) := by
  intro u hu
  obtain ⟨C, h⟩ := e u hu
  obtain ⟨C', h'⟩ := e' u hu
  refine ⟨max C C', fun E _ x hx hx' hE => ?_⟩
  have h0 := (cost_pos E u).le
  rcases hx' with hx' | hx'
  · exact (h E x hx hx' hE).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left ..) h0))
  · exact (h' E x hx hx' hE).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) h0))

end Estimate

lemma closed_locus (p : Poly) : Closed (locus p) := by
  refine ⟨{p}, ?_⟩
  ext x
  simp [locus]

lemma avoiding {p : Poly} (hp : p ≠ 0) : ∃ x, U x ∧ x ∉ locus p := by
  let f : Poly := -1 - X 0 - X 1
  have hf : f ≠ 0 := by
    intro h
    simpa [f] using congrArg (eval 0) h
  have hn : X 0 * X 1 * f * p ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) hf) hp
  rw [Ne, MvPolynomial.funext_iff, not_forall] at hn
  obtain ⟨x, hx⟩ := hn
  rw [map_zero] at hx
  simp only [f, map_mul, eval_X, map_sub, map_neg, map_one,
    ← ne_eq, mul_ne_zero_iff] at hx
  refine ⟨x, fun i => ?_, fun h => hx.2 h.2⟩
  fin_cases i
  · exact one_ne_zero
  · exact hx.1.1.1
  · exact hx.1.1.2
  · exact hx.1.2

lemma exceptional_mk {s : Curve} (hs : Box c s) : locus s.poly ⊆ exceptional c :=
  Set.subset_biUnion_of_mem (show s.poly ∈ bad c from ⟨s, hs, rfl⟩)

lemma exceptional_out {x} (hx : x ∈ exceptional c) :
    ∃ s : Curve, Box c s ∧ x ∈ locus s.poly := by
  obtain ⟨_, ⟨s, hs, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨s, hs, hx⟩

namespace Criterion

variable (h : Criterion c)
include h

lemma minimal {Z} (hZ : Closed Z) (e : Estimate c Zᶜ) :
    exceptional c ⊆ Z := by
  obtain ⟨ps, rfl⟩ := hZ
  obtain ⟨C, hC⟩ := e 1 one_pos
  intro y hy
  obtain ⟨s, hs, hy⟩ := exceptional_out hy
  obtain ⟨E, hE, he⟩ := h.forced s hs
  refine ⟨hy.1, fun p hp => ?_⟩
  by_contra hn
  obtain ⟨x, ⟨hx, hx'⟩, hmem, hlt⟩ := he (C * cost 1 E) p
    ⟨y, hy, fun h => hn h.2⟩
  exact hlt.not_ge (hC E x hx.1 (fun h => hx' ⟨h.1, h.2 p hp⟩) hmem)

lemma no_isolated (p : Poly) (hne : (exceptional c \ locus p).Nonempty) :
    (exceptional c \ locus p).Infinite := by
  obtain ⟨y, hy, hy'⟩ := hne
  obtain ⟨s, hs, hy⟩ := exceptional_out hy
  obtain ⟨E, hE, he⟩ := h.forced s hs
  intro hf
  let excess x := hgt (coords x) - c * rad E (coords x)
  obtain ⟨M, hM⟩ := (hf.image excess).bddAbove
  obtain ⟨x, ⟨hx, hx'⟩, _, hlt⟩ := he M p ⟨y, hy, hy'⟩
  have hle : excess x ≤ M := hM ⟨x, ⟨exceptional_mk hs hx, hx'⟩, rfl⟩
  exact hlt.not_ge (sub_le_iff_le_add'.mp hle)

end Criterion

end
end OAI.NumberTheory.Vojta.Unbounded.Four
