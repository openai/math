module

public import OAI.NumberTheory.Langlands.Layout.Supported
public import OAI.NumberTheory.Langlands.RankAdapters
public import OAI.NumberTheory.Langlands.Layout.Align
import OAI.NumberTheory.Langlands.LayoutBipro
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.Split.SplitLength
import Mathlib.Tactic.Linarith

/-!
# Representing layouts of balanced families

* `Supported.refines`: refinement interface via inclusion of subobjects.
* `Balanced.exists_layout`: a representing layout exists with small defect.
* `Balanced.aligns`: coherence of supported layouts.
-/

public section

namespace OAI.NumberTheory.Langlands

open WeightMonodromy.Incidence Finset
open scoped Ac

variable {C : Ac} [Abel C] {X : C} {ι κ : Type*} {V : ι → Sb X}
  {m : ι → ℝ} {ℓ : Length C ℝ} {ε : ℝ} {L L' : Layout X ι}

namespace Layout

theorem Supported.mono {V' : ι → Sb X} (h : L.Supported V) (h' : V ≤ V') :
    L.Supported V' :=
  fun i => (h i).trans (L.pack.flip.push_mono (h' i))

theorem Supported.aligns [Finite ι] (h : L.Supported V) (h' : L'.Represents V)
    (he : 2 * (L.defect ℓ + L'.defect ℓ) ≤ ε) : L.Aligns ℓ L' ε := by
  refine Aligns.of_total ?_ he
  intro i x hx
  obtain ⟨z, hz, hxz⟩ := h i hx
  obtain ⟨y, hy, hyz⟩ := h'.le i hz
  exact ⟨y, hy, z, hxz, hyz⟩

theorem Supported.map [Finite ι] {W : κ → Sb X} (h : L.Supported V)
    (f : ι → κ) (hVW : ∀ i, V i ≤ W (f i)) :
    (L.map f).Supported W := by
  intro j
  change L.split.part (f ⁻¹' {j}) ≤ L.pack.flip.push (W j)
  apply Split.part_le
  intro i hi
  change f i = j at hi
  rw [← hi]
  exact (h i).trans (L.pack.flip.push_mono (hVW i))

theorem Supported.refines [Finite ι] [Finite κ] {M : Layout X κ} {W : κ → Sb X}
    (h : L.Supported V) (h' : M.Represents W) {f : ι → κ} (hVW : ∀ i, V i ≤ W (f i))
    (he : 2 * (L.defect ℓ + M.defect ℓ) ≤ ε) : L.Refines ℓ M f ε :=
  (h.map f hVW).aligns h' he

theorem Represents.le_push (h : L.Represents V) (s : Finset ι) :
    s.sup V ≤ L.pack.push (L.split.part s) := by
  rw [Split.part_finset]
  exact Finset.sup_le fun i hi => (h.le i).trans (L.pack.push_mono (le_sup hi))

theorem Supported.part (h : L.Supported V) (s : Finset ι) :
    L.split.part s ≤ L.pack.flip.push (s.sup V) := by
  rw [Split.part_finset]
  exact Finset.sup_le fun i hi => (h i).trans (L.pack.flip.push_mono (le_sup hi))

theorem Supported.push_le (h : L.Supported V) (s : Finset ι) :
    L.pack.push (L.split.part s) ≤ s.sup V ⊔ L.pack.mulVal := by
  apply (L.pack.push_mono (h.part s)).trans
  rw [← RelA.pull, RelA.push_pull]
  exact sup_le_sup_right inf_le_left _

theorem Represents.push_part (h : L.Represents V) (s : Finset ι) :
    L.pack.push (L.split.part s) = s.sup V ⊔ L.pack.mulVal :=
  le_antisymm (h.supported.push_le s)
    (_root_.sup_le (h.le_push s) (L.pack.mulVal_le_push _))

theorem Represents.range [Fintype ι] (h : L.Represents V) :
    L.pack.range = univ.sup V ⊔ L.pack.mulVal := by
  simpa using h.push_part univ

theorem Represents.map [Fintype ι] (h : L.Represents V) (f : ι → κ) :
    (L.map f).Represents (groupSup f V) := by
  classical
  have hs (j) : (L.map f).split.block j = L.split.part ↑({i | f i = j} : Finset ι) := by
    change L.split.part (f ⁻¹' {j}) = _
    congr 1
    ext
    simp
  constructor
  · intro j
    rw [hs]
    exact h.supported.part _
  · intro j
    rw [hs]
    exact h.le_push _

end Layout

namespace WeightMonodromy.Incidence

/-- Construct representing layout with chosen noise floor. -/
theorem layout_at_noise [Finite ι] (ℓ : Length C ℝ) (V : ι → Sb X) (N : Sb X) :
    ∃ L : Layout X ι, L.Represents V ∧ L.pack.mulVal = N ∧
      ∀ i, ℓ.sb (L.split.block i) = gain ℓ.sb (V i) N := by
  let W i := N.proj.push (V i)
  let A i := (W i).obj
  let d : Mor (bipro A) N.quot := bipro.desc (fun i => (W i).incl)
  let L : Layout X ι := ⟨_, bipro.split A, d.asRel ≫ᵣ N.proj.asRel.flip⟩
  have hb (i) : L.split.block i = (bipro.incl A i).range := bipro.split_block ..
  have hd (i) : d.push (L.split.block i) = W i := by
    rw [hb, ← Mor.range_seq, bipro.incl_desc, Sb.range_incl]
  refine ⟨L, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i x hx
    have hm : d x ∈ W i := by rw [← hd]; exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := hm
    exact ⟨y, hy, d x, rfl, he⟩
  · intro i y hy
    have hm : N.proj y ∈ W i := ⟨y, hy, rfl⟩
    rw [← hd] at hm
    obtain ⟨x, hx, he⟩ := hm
    exact ⟨x, hx, N.proj y, he, rfl⟩
  · simp [L, RelA.mulVal_seq]
  · intro i
    rw [hb, ← Length.rk, ℓ.rk_monic (bipro.incl_monic ..)]
    change ℓ.sb (N.proj.push (V i)) = _
    rw [gain, eq_sub_iff_add_eq]
    simpa using ℓ.sb_push_add N.proj (V i)

variable [Fintype ι]

structure Presents (ℓ : Length C ℝ) (L : Layout X ι) (V : ι → Sb X)
    (m : ι → ℝ) (ε : ℝ) : Prop where
  represents : L.Represents V
  defect : L.defect ℓ ≤ 14 * ε
  part_le (s : Finset ι) : ℓ.sb (L.split.part s) ≤ ℓ.sb (s.sup V)
  deviation : ∑ i, |ℓ.sb (L.split.block i) - m i| ≤ 8 * ε

theorem Presents.supported (h : Presents ℓ L V m ε) : L.Supported V := h.represents.supported

theorem Presents.block_le (h : Presents ℓ L V m ε) (i) :
    ℓ.sb (L.split.block i) ≤ ℓ.sb (V i) := by
  simpa [Split.block] using h.part_le {i}

theorem Balanced.exists_layout (h : Balanced ℓ.sb V m ε) :
    ∃ L, Presents ℓ L V m ε := by
  obtain ⟨N, hn, hc⟩ := h.exists_clears ℓ.isRank
  obtain ⟨L, hL, hm, hb⟩ := layout_at_noise ℓ V N
  have hp (s : Finset ι) : ℓ.sb (L.split.part s) ≤ ℓ.sb (s.sup V) := by
    rw [Split.len_part_finset]
    simp_rw [hb]
    exact hc s
  refine ⟨L, hL, ?_, hp, ?_⟩
  · rw [Layout.defect, RelA.defect, RelA.rank, hL.range, hm]
    have h1 := hp univ
    have h2 := (abs_sub_le_iff.mp h.total).2
    have h3 := (abs_sub_le_iff.mp (h.error univ)).2
    simp only [coe_univ, Split.part_univ, Length.sb_top] at h1 h2
    have h4 : ℓ.sb (univ.sup V) ≤ ℓ.sb (univ.sup V ⊔ N) := ℓ.sb_mono le_sup_left
    linarith only [h1, h2, h3, h4, hn]
  · simp_rw [hb]
    exact (hc.deviation ℓ.isRank h).trans (by linarith only [hn])

theorem Balanced.aligns (h : Balanced ℓ.sb V m ε) (hL : L.Supported V)
    (hL' : L'.Supported V) {δ : ℝ}
    (he : 2 * (L.defect ℓ + L'.defect ℓ) + 56 * ε ≤ δ) :
    L.Aligns ℓ L' δ := by
  obtain ⟨_, hM⟩ := h.exists_layout
  apply Layout.Aligns.mono ((hL.aligns hM.represents le_rfl).trans
    (hL'.aligns hM.represents le_rfl).symm)
  linarith only [he, hM.defect]

end WeightMonodromy.Incidence
end OAI.NumberTheory.Langlands
