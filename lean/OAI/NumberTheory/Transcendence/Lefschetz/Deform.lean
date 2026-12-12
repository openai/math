module

public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact

/-! # Pushing into a target

A topological deformation lemma. We have a compact set of states, a
forward-invariant target, a notion of allowed motion that strictly
increases a real height if nontrivial, and a local progress condition.
Then we can deform into the target. No uniqueness, differentiability,
etc. as for flows is required.
-/

open Set Filter Function Topology
open scoped unitInterval

noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

variable {X : Type*} [TopologicalSpace X]

namespace DeformAux

private structure Setup (X : Type*) [TopologicalSpace X] where
  h : X → ℝ
  G : Set X
  K : Set X
  r : X → X → Prop
  cont : Continuous h
  refl (x) : r x x
  trans {x y z} : r x y → r y z → r x z
  inc {x y} : r x y → x = y ∨ h x < h y
  good {x y} : r x y → x ∈ G → y ∈ G
  ck : IsCompact K
  stable {x y} : r x y → x ∈ K → y ∈ K ∨ y ∈ interior G

private structure Step (s : Setup X) where
  F : I × X → X
  cont : Continuous F
  zero (x) : F (0, x) = x
  ok (t x) : s.r x (F (t, x))

private def Step.refl (s : Setup X) : Step s :=
  ⟨Prod.snd, continuous_snd, fun _ ↦ rfl, fun _ _ ↦ s.refl _⟩

variable {s : Setup X}

private def Step.thenDo (f g : Step s) : Step s where
  F p := g.F (p.1, f.F p)
  cont := g.cont.comp (continuous_fst.prodMk f.cont)
  zero x := by rw [f.zero, g.zero]
  ok t x := s.trans (f.ok t x) (g.ok t _)

private abbrev Step.out (f : Step s) (x : X) := f.F (1, x)

private lemma Step.cont_out (f : Step s) : Continuous f.out :=
  f.cont.comp (continuous_const.prodMk continuous_id)

private def Step.progress (f : Step s) : Set X :=
  {x | s.h x < s.h (f.out x)} ∪ interior (f.out ⁻¹' s.G)

private lemma Step.open_progress (f : Step s) : IsOpen f.progress :=
  (isOpen_lt s.cont (s.cont.comp f.cont_out)).union isOpen_interior

private lemma Step.progress_thenDo (f g : Step s) :
    f.progress ∪ g.progress ⊆ (f.thenDo g).progress := by
  intro x hx
  rcases s.inc (f.ok 1 x) with e|h
  · change x = f.out x at e
    rcases hx with (h|h)|(h|h)
    · exact absurd (show s.h x < s.h (f.out x) from h) (by rw [← e]; exact lt_irrefl _)
    · have sub : f.out ⁻¹' s.G ⊆ (f.thenDo g).out ⁻¹' s.G := fun y ↦ s.good (g.ok 1 (f.out y))
      exact Or.inr (interior_mono sub h)
    · exact Or.inl (show s.h x < s.h (g.out (f.out x)) by rw [← e]; exact h)
    · rw [e] at h
      exact Or.inr (preimage_interior_subset_interior_preimage f.cont_out h)
  · refine Or.inl (lt_of_lt_of_le h ?_)
    rcases s.inc (g.ok 1 (f.out x)) with e|h'
    · exact (congrArg s.h e).le
    · exact h'.le

private lemma progress_all (h : ∀ x ∈ s.K, ∃ f : Step s, x ∈ f.progress) :
    ∃ f : Step s, s.K ⊆ f.progress := by
  apply s.ck.induction_on (p := fun T ↦ ∃ f : Step s, T ⊆ f.progress)
  · exact ⟨.refl s, empty_subset _⟩
  · rintro _ _ sub ⟨f, hf⟩; exact ⟨f, sub.trans hf⟩
  · rintro _ _ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f.thenDo g, (union_subset_union hf hg).trans (f.progress_thenDo g)⟩
  · intro x hx
    obtain ⟨f, hf⟩ := h x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (f.open_progress.mem_nhds hf), f, Subset.refl _⟩

private lemma all_into (f : Step s) (hf : s.K ⊆ f.progress) :
    ∃ g : Step s, s.K ⊆ interior (g.out ⁻¹' s.G) := by
  let W (n : ℕ) := interior (f.out^[n] ⁻¹' s.G)
  have op (n) : IsOpen (W n) := isOpen_interior
  have mono : Monotone W := monotone_nat_of_le_succ fun n ↦ by
    simp only [W, iterate_succ']
    exact interior_mono (fun y ↦ s.good (f.ok 1 (f.out^[n] y)))
  have cover : s.K ⊆ ⋃ n, W n := by
    by_contra bad
    obtain ⟨x, ⟨hx, hw⟩, max⟩ := (s.ck.diff (isOpen_iUnion op)).exists_isMaxOn
      (sdiff_nonempty.mpr bad) s.cont.continuousOn
    have out : f.out x ∉ ⋃ n, W n := by
      intro H
      obtain ⟨n, hn⟩ := mem_iUnion.mp H
      exact hw (mem_iUnion.mpr ⟨n+1,
        preimage_interior_subset_interior_preimage f.cont_out hn⟩)
    rcases s.stable (f.ok 1 x) hx with hy|hy
    · rcases hf hx with inc|win
      · exact not_lt_of_ge (show s.h (f.out x) ≤ s.h x from max ⟨hy, out⟩) inc
      · exact hw (mem_iUnion.mpr ⟨1, win⟩)
    · exact out (mem_iUnion.mpr ⟨0, hy⟩)
  obtain ⟨n, hn⟩ := s.ck.elim_directed_cover W op cover mono.directed_le
  have it (k : ℕ) : ∃ g : Step s, g.out = f.out^[k] := by
    induction k with
    | zero => exact ⟨.refl s, rfl⟩
    | succ k ih =>
      obtain ⟨g, e⟩ := ih
      exact ⟨f.thenDo g, by rw [iterate_succ, ← e]; rfl⟩
  obtain ⟨g, e⟩ := it n
  exact ⟨g, by rw [e]; exact hn⟩

private lemma progress_local [NormalSpace X] [RegularSpace X] (x : X) (F : I × X → X)
    (hF : ∀ᶠ y in 𝓝 x, F (0, y) = y ∧ ∀ t : I, ContinuousAt F (t, y) ∧ s.r y (F (t, y)))
    (hp : s.h x < s.h (F (1, x)) ∨ ∀ᶠ y in 𝓝 x, F (1, y) ∈ s.G) :
    ∃ f : Step s, x ∈ f.progress := by
  classical
  obtain ⟨U, hu, ou, xu⟩ := mem_nhds_iff.mp hF
  obtain ⟨K, k, ck, hku⟩ := exists_mem_nhds_isClosed_subset (ou.mem_nhds xu)
  obtain ⟨L, l, cl, hl⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr k)
  obtain ⟨a, a₀, a₁, ar⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := K)).isClosed_compl cl (disjoint_left.mpr fun _ hy h ↦ hy (hl h))
  let b (y : X) : I := ⟨a y, ar y⟩
  let g (p : I × X) := (p.1 * b p.2, p.2)
  have cg : Continuous g := by unfold g b; fun_prop
  let P (p : I × X) := if p.2 ∈ U then F (g p) else p.2
  have off (p) (hp : p.2 ∉ interior K) : P p = p.2 := by
    unfold P
    split
    · rename_i h
      simpa [g, show b p.2 = 0 from Subtype.ext (a₀ hp)] using (hu h).1
    · rfl
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun p ↦ by
    by_cases hy : p.2 ∈ K
    · have h := hku hy
      have c : ContinuousAt F (g p) := ((hu h).2 _).1
      have cf : ContinuousAt (F ∘ g) p := c.comp cg.continuousAt
      exact cf.congr ((ou.preimage continuous_snd).eventually_mem h |>.mono
        fun _ h' ↦ (ite_eq_left h').symm)
    · exact continuousAt_snd.congr
        ((ck.isOpen_compl.preimage continuous_snd).eventually_mem hy |>.mono
          fun p' h ↦ (off p' (fun e ↦ h (interior_subset e))).symm)
  let f : Step s := {
    F := P
    cont := cp
    zero := fun y ↦ by
      by_cases h : y ∈ U
      · simpa [P, h, g] using (hu h).1
      · exact ite_eq_right h
    ok := fun t y ↦ by
      unfold P
      split
      · rename_i h; exact ((hu h).2 _).2
      · exact s.refl y
  }
  have eq : ∀ᶠ y in 𝓝 x, F (1, y) = f.out y := by
    filter_upwards [l, ou.mem_nhds xu] with y hl' hu'
    show _ = P _
    simp [P, g, hu', show b y = 1 from Subtype.ext (a₁ hl')]
  refine ⟨f, ?_⟩
  rcases hp with inc|win
  · rw [eq.self_of_nhds] at inc
    exact Or.inl inc
  · exact Or.inr (mem_interior_iff_mem_nhds.mpr
      ((win.and eq).mono fun y h ↦ show f.out y ∈ _ from h.2 ▸ h.1))

end DeformAux

open DeformAux

/-- Deformation into a target `G`, near a compact set `K`.

`r` defines admissible motions. Under these motions a height `h` must
increase strictly unless we are stationary. The target is positively
invariant, and exiting `K` must put us in the interior of the target.

To produce a deformation (moving points of `X` subject to `r`) ending
in the target near `K`, we only need a local progress condition `step`:
at each point of `K` a local admissible deformation that increases height
at that point or sends its neighbourhood into the target. -/
public lemma deform [RegularSpace X] [NormalSpace X]
    (h : X → ℝ) (G K : Set X) (r : X → X → Prop) (ch : Continuous h) (ck : IsCompact K)
    (refl : ∀ x, r x x) (trans : ∀ {x y z}, r x y → r y z → r x z)
    (inc : ∀ {x y}, r x y → x = y ∨ h x < h y)
    (good : ∀ {x y}, r x y → x ∈ G → y ∈ G)
    (stable : ∀ {x y}, r x y → x ∈ K → y ∈ K ∨ y ∈ interior G)
    (step : ∀ x ∈ K, ∃ F : I × X → X,
      (∀ᶠ y in 𝓝 x, F (0, y) = y ∧ ∀ t, ContinuousAt F (t, y) ∧ r y (F (t, y))) ∧
      (h x < h (F (1, x)) ∨ ∀ᶠ y in 𝓝 x, F (1, y) ∈ G)) :
    ∃ F : I × X → X, Continuous F ∧ (∀ x, F (0, x) = x) ∧ (∀ t x, r x (F (t, x))) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, F (1, y) ∈ G) := by
  let s : Setup X := ⟨h, G, K, r, ch, refl, trans, inc, good, ck, stable⟩
  obtain ⟨f, hf⟩ := progress_all (s := s) fun x hx ↦ by
    obtain ⟨F, hF, hp⟩ := step x hx
    exact progress_local x F hF hp
  obtain ⟨g, hg⟩ := all_into f hf
  exact ⟨g.F, g.cont, g.zero, g.ok, fun _ hx ↦ mem_interior_iff_mem_nhds.mp (hg hx)⟩

end OAI.NumberTheory.Transcendence.Betti
