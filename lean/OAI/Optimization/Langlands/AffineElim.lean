module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Eliminating directions in a max of finitely many affine functions

We use Fourier-Motzkin elimination, keeping convex combination certificates.
-/

public section

namespace OAI.Optimization.Langlands.AffineElim

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

local notation "A" => E →ᵃ[ℝ] ℝ

private theorem squeezeFinite {s t : Set ℝ} (hs : s.Finite) (ht : t.Finite)
    (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) : (upperBounds s ∩ lowerBounds t).Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | hs'
  · rw [upperBounds_empty, univ_inter]
    exact ht.bddBelow
  rcases t.eq_empty_or_nonempty with rfl | ht'
  · rw [lowerBounds_empty, inter_univ]
    exact hs.bddAbove
  exact exists_between_of_forall_le hs' ht' h

private theorem div_le {a b f g h : ℝ} (ha : a < 0) (hb : 0 < b)
    (hh : b / (b - a) * f + -a / (b - a) * g ≤ h) :
    (h - f) / a ≤ (h - g) / b := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀
    (sub_pos.mpr (ha.trans hb))] at hh
  rw [← neg_div_neg_eq (h - f) a, div_le_div_iff₀ (neg_pos.mpr ha) hb]
  linarith only [hh]

private theorem step (v : E) {s : Set (A)} (hs : s.Finite) :
    ∃ t : Set (A), t.Finite ∧ t ⊆ convexHull ℝ s ∧
      (∀ f ∈ t, f.linear v = 0) ∧
      ∀ x h, (∀ f ∈ t, f x ≤ h) → ∃ r : ℝ, ∀ f ∈ s, f (r • v + x) ≤ h := by
  let d (f : A) := f.linear v
  let n := {f ∈ s | d f < 0}
  let p := {f ∈ s | 0 < d f}
  have hn : n.Finite := hs.sep _
  have hp : p.Finite := hs.sep _
  let mix (f g : A) :=
    (d g / (d g - d f)) • f + (-d f / (d g - d f)) • g
  refine ⟨{f ∈ s | d f = 0} ∪ image2 mix n p, (hs.sep _).union (hn.image2 mix hp),
    ?_, ?_, ?_⟩
  · rintro f (⟨h, _⟩ | ⟨f, ⟨hf, hf'⟩, g, ⟨hg, hg'⟩, rfl⟩)
    · exact subset_convexHull _ _ h
    · have h := sub_pos.mpr (hf'.trans hg')
      exact convex_convexHull _ _ (subset_convexHull _ _ hf) (subset_convexHull _ _ hg)
        (div_nonneg hg'.le h.le) (div_nonneg (neg_nonneg.mpr hf'.le) h.le)
        (by rw [← add_div, ← sub_eq_add_neg, div_self h.ne'])
  · rintro f (⟨_, h⟩ | ⟨f, _, g, _, rfl⟩)
    · exact h
    · change d g / _ * d f + -d f / _ * d g = 0
      ring
  · intro x h hx
    let q (f : A) := (h - f x) / d f
    have hh : ∀ a ∈ q '' n, ∀ b ∈ q '' p, a ≤ b := by
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
      exact div_le hf.2 hg.2 (hx _ (Or.inr ⟨f, hf, g, hg, rfl⟩))
    obtain ⟨r, hr, hr'⟩ := squeezeFinite (hn.image q) (hp.image q) hh
    refine ⟨r, fun f hf => ?_⟩
    have hl : f (r • v + x) = r * d f + f x := by
      simpa only [d, vadd_eq_add, map_smul, smul_eq_mul] using f.map_vadd x (r • v)
    rw [hl, ← le_sub_iff_add_le]
    rcases lt_trichotomy (d f) 0 with H | H | H
    · exact (div_le_iff_of_neg H).mp (hr ⟨f, ⟨hf, H⟩, rfl⟩)
    · rw [H, mul_zero, sub_nonneg]
      exact hx _ (Or.inl ⟨hf, H⟩)
    · exact (le_div_iff₀ H).mp (hr' ⟨f, ⟨hf, H⟩, rfl⟩)

private theorem convex_ker (v : E) : Convex ℝ {f : A | f.linear v = 0} := by
  intro f hf g hg a b _ _ _
  change f.linear v = 0 at hf
  change g.linear v = 0 at hg
  change a * f.linear v + b * g.linear v = 0
  rw [hf, hg, mul_zero, mul_zero, add_zero]

/-- Eliminate a finite-dimensional space of directions `V` from finitely many
affine inequalities: a threshold at `x` for the new forms `t` is feasible at
some point over `x` for the original family. (The converse follows by the
convex hull certificate.) -/
theorem eliminate {V : Submodule ℝ E} (hV : V.FG) {s : Set (A)} (hs : s.Finite) :
    ∃ t : Set (A), t.Finite ∧ t ⊆ convexHull ℝ s ∧
      (∀ f ∈ t, ∀ v ∈ V, f.linear v = 0) ∧
      ∀ x h, (∀ f ∈ t, f x ≤ h) → ∃ v ∈ V, ∀ f ∈ s, f (v + x) ≤ h := by
  induction V, hV using Submodule.fg_induction generalizing s with
  | singleton v =>
    obtain ⟨t, ht, sub, kill, up⟩ := step v hs
    refine ⟨t, ht, sub, ?_, fun x h hx => ?_⟩
    · intro f hf w hw
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_smul, kill _ hf, smul_zero]
    · obtain ⟨r, hr⟩ := up x h hx
      exact ⟨_, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, hr⟩
  | sup V W _ _ ih jh =>
    obtain ⟨t, ht, sub, kill, up⟩ := ih hs
    obtain ⟨t', ht', sub', kill', up'⟩ := jh ht
    refine ⟨t', ht', sub'.trans (convexHull_min sub (convex_convexHull _ _)), ?_, ?_⟩
    · intro f hf x hx
      obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add, kill' _ hf _ hw, add_zero]
      exact convexHull_min (fun g hg => kill _ hg _ hv) (convex_ker v) (sub' hf)
    · intro x h hx
      obtain ⟨w, hw, hw'⟩ := up' x h hx
      obtain ⟨v, hv, hv'⟩ := up _ h hw'
      exact ⟨v + w, Submodule.mem_sup.mpr ⟨v, hv, w, hw, rfl⟩, by rw [add_assoc]; exact hv'⟩

/-- The new forms capture all lower bounds of `max s` along each fiber. -/
theorem capture {V : Submodule ℝ E} (hV : V.FG) {s : Set (A)} (hs : s.Finite) :
    ∃ t : Set (A), t.Finite ∧ t ⊆ convexHull ℝ s ∧
      (∀ f ∈ t, ∀ v ∈ V, f.linear v = 0) ∧
      ∀ x h, (∀ v ∈ V, ∃ f ∈ s, h ≤ f (v + x)) → ∃ f ∈ t, h ≤ f x := by
  obtain ⟨t, ht, sub, kill, up⟩ := eliminate hV hs
  refine ⟨t, ht, sub, kill, fun x h hx => ?_⟩
  have low {a} (ha : ∀ g ∈ t, g x ≤ a) : h ≤ a := by
    obtain ⟨v, hv, hv'⟩ := up _ _ ha
    obtain ⟨f, hf, h'⟩ := hx v hv
    exact h'.trans (hv' _ hf)
  rcases t.eq_empty_or_nonempty with rfl | ne
  · obtain ⟨a, ha⟩ := exists_lt h
    exact (ha.not_ge (low (by simp))).elim
  · obtain ⟨f, hf, hf'⟩ := t.exists_max_image (fun g => g x) ht ne
    exact ⟨f, hf, low hf'⟩

end OAI.Optimization.Langlands.AffineElim
