module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Envelope
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Ring

/-! Local patching of envelopes. Rather than pre-form a partition of
unity, we blend in one local bound at a time. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] (Q : (X → ℝ) → Prop)

/-- Hypotheses for patching in the class `Q`. -/
structure CanBlend : Prop where
  zero : Q 0
  mix {u f} (v : ℝ) : Q u → Q f → Q (fun x => u x * v + (1-u x) * f x)
  bump (x : X) {s} : s ∈ 𝓝 x →
    ∃ u, Q u ∧ Continuous u ∧ HasCompactSupport u ∧
      tsupport u ⊆ s ∧ (∀ y, u y ∈ Icc (0 : ℝ) 1) ∧ ∀ᶠ y in 𝓝 x, u y = 1

theorem canBlend_true [LocallyCompactSpace X] [T2Space X] :
    CanBlend (fun _ : X → ℝ => True) where
  zero := trivial
  mix _ _ _ := trivial
  bump x _ hs := by
    obtain ⟨K,hK,hx,hKs⟩ :=
      exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hs)
    obtain ⟨u,h1,hc,hs',hmem⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      hK isOpen_interior hKs
    exact ⟨u,trivial,u.continuous,hc,hs'.trans interior_subset,hmem,
      mem_of_superset (mem_interior_iff_mem_nhds.mp hx) h1⟩

variable {Q}

private theorem mix_bounds {u v w : ℝ} (h : u ∈ Icc (0 : ℝ) 1) :
    min v w ≤ u * v + (1-u) * w ∧ u * v + (1-u) * w ≤ max v w := by
  have H (s : ℝ) : u * s + (1-u) * s = s := by ring
  exact ⟨(H _).symm.le.trans (add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left ..) h.1)
      (mul_le_mul_of_nonneg_left (min_le_right ..) (sub_nonneg.mpr h.2))),
    (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) h.1)
      (mul_le_mul_of_nonneg_left (le_max_right ..) (sub_nonneg.mpr h.2))).trans (H _).le⟩

theorem CanBlend.exists_envelope_under (B : CanBlend Q)
    (a : Pattern X) (P : X → ℝ → Prop)
    (down : ∀ x, ∀ v w : ℝ, 0 ≤ v → v ≤ w → P x w → P x v)
    (local_bound : ∀ x ∈ a.carrier, ∃ t : ℝ, a x < t ∧ ∀ᶠ y in 𝓝 x, P y t) :
    ∃ F, a.Envelope F ∧ Q F.height ∧ ∀ y ∈ F.carrier, P y (F y) := by
  let Good (f : X → ℝ) := Q f ∧ Continuous f ∧ HasCompactSupport f ∧
    (∀ y, 0 ≤ f y) ∧ ∀ y ∈ tsupport f, P y (f y)
  let Raise (s : Set X) := ∀ f, Good f → ∃ g, Good g ∧
    ∀ y, (y ∈ s ∨ a y < f y) → a y < g y
  suffices h : Raise a.carrier by
    have h0 : Good 0 :=
      ⟨B.zero, continuous_const, HasCompactSupport.zero, fun _ => le_rfl, by simp⟩
    obtain ⟨f, ⟨q,c,k,n,p⟩, h⟩ := h 0 h0
    exact ⟨cutoff f c n k,
      ⟨isCutoff_cutoff .., fun y hy => h y (Or.inl hy)⟩, q,p⟩
  refine a.isCompact.induction_on ?_ ?_ ?_ ?_
  · exact fun f hf => ⟨f,hf,fun _ h => h.resolve_left id⟩
  · intro s t st ht f hf
    obtain ⟨g,hg,h⟩ := ht f hf
    exact ⟨g,hg, fun y hy => h y (hy.imp_left (fun h => st h))⟩
  · intro s t hs ht f hf
    obtain ⟨g,hg,h⟩ := hs f hf
    obtain ⟨g',hg',h'⟩ := ht g hg
    refine ⟨g',hg',?_⟩
    rintro y ((ys|yt)|hy)
    · exact h' y (Or.inr (h y (Or.inl ys)))
    · exact h' y (Or.inl yt)
    · exact h' y (Or.inr (h y (Or.inr hy)))
  intro x hx
  obtain ⟨t,hxt,hP⟩ := local_bound x hx
  have ht := ((a.nonneg x).trans_lt hxt).le
  obtain ⟨u,qu,cu,ku,su,hu,ou⟩ := B.bump x ((a.upper x _ hxt).and hP)
  refine ⟨{y | u y = 1}, mem_nhdsWithin_of_mem_nhds ou, ?_⟩
  rintro f ⟨qf,cf,kf,nf,pf⟩
  let g := fun y => u y * t + (1-u y) * f y
  have ng (y) : 0 ≤ g y := (le_min ht (nf y)).trans (mix_bounds (hu y)).1
  have off (y) (hy : y ∉ tsupport u) : g y = f y := by
    simp [g, image_eq_zero_of_notMem_tsupport hy]
  refine ⟨g, ⟨B.mix _ qu qf,
    (cu.mul continuous_const).add ((continuous_const.sub cu).mul cf),
    ku.mul_right.add kf.mul_left, ng, ?_⟩, ?_⟩
  · intro y hy
    by_cases h : y ∈ tsupport u
    · apply down y _ _ (ng y) (mix_bounds (hu y)).2
      rcases le_or_gt (f y) t with hf|hf
      · rw [max_eq_left hf]; exact (su h).2
      · rw [max_eq_right hf.le]
        exact pf y (subset_closure (ht.trans_lt hf).ne')
    · have sub : tsupport g ⊆ tsupport u ∪ tsupport f :=
        (tsupport_add _ _).trans
          (union_subset_union tsupport_mul_subset_left tsupport_mul_subset_right)
      rw [off y h]
      exact pf y ((sub hy).resolve_left h)
  · rintro y (hy|hy)
    · change u y = 1 at hy
      have h : y ∈ tsupport u := subset_closure (show u y ≠ 0 by rw [hy]; exact one_ne_zero)
      simpa [g,hy] using (su h).1
    · by_cases h : y ∈ tsupport u
      · exact (lt_min (su h).1 hy).trans_le (mix_bounds (hu y)).1
      · rw [off y h]; exact hy

/-- Patch local bounds into one envelope whose height still satisfies
the constraint on its entire designated support. -/
theorem exists_envelope_under [LocallyCompactSpace X] [T2Space X]
    (a : Pattern X) (P : X → ℝ → Prop)
    (down : ∀ x, ∀ v w : ℝ, 0 ≤ v → v ≤ w → P x w → P x v)
    (local_bound : ∀ x ∈ a.carrier, ∃ t : ℝ, a x < t ∧ ∀ᶠ y in 𝓝 x, P y t) :
    ∃ F, a.Envelope F ∧ ∀ y ∈ F.carrier, P y (F y) := by
  rcases canBlend_true.exists_envelope_under a P down local_bound with ⟨F,h,-,hp⟩
  exact ⟨F,h,hp⟩

theorem exists_envelope [LocallyCompactSpace X] [T2Space X] (a : Pattern X) :
    ∃ F, a.Envelope F := by
  obtain ⟨F,h,-⟩ := a.exists_envelope_under (fun _ _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun x _ => ⟨_,lt_add_one (a x), eventually_true _⟩)
  exact ⟨F,h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
