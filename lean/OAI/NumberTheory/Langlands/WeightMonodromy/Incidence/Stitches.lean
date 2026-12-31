module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
public import OAI.NumberTheory.Langlands.Represent
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Light
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MixerBasic
import OAI.NumberTheory.Langlands.Split.SplitLength

/-!
# Stitching and batch erasure
-/

public section

/-!
## Stitching layouts

A square with arithmetic links gives a Stitch between supported
rows. Its layout Presents the edge family, so in particular sizes are
near the predicted ones.

We also give some lemmas for transporting batches to the layouts.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Packets Function Finset

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C} {ι κ : Type}
variable {A : Layout X ι} {V : ι → Sb X} {m : ι → ℝ} {ε : ℝ}

/-- A layout is settled if supported and low-defect. -/
structure Settled (A : Layout X ι) (V : ι → Sb X) (ε : ℝ) : Prop where
  supported : A.Supported V
  defect : A.defect (len C) ≤ 14 * ε

lemma Settled.mono {V' : ι → Sb X} {ε' : ℝ} (h : Settled A V ε)
    (hle : V ≤ V') (he : ε ≤ ε') : Settled A V' ε' :=
  ⟨h.supported.mono hle, h.defect.trans (by gcongr)⟩

variable [Fintype ι]

lemma Presents.settled (h : Presents (len C) A V m ε) : Settled A V ε :=
  ⟨h.supported, h.defect⟩

lemma Settled.refines [Finite κ] {B : Layout X κ} {U : κ → Sb X}
    (h : Settled B U ε) (hv : Balanced (len C).sb V m ε) (hA : Settled A V ε)
    {f : κ → ι} (hle : ∀ j, U j ≤ V (f j)) {δ} (hδ : 112 * ε ≤ δ) :
    B.Refines (len C) A f δ := by
  apply hv.aligns (h.supported.map f hle) hA.supported
  change 2 * (B.defect (len C) + A.defect (len C)) + _ ≤ _
  linarith only [hδ, h.defect, hA.defect]

section

variable {K : GField} {bad : Set (FinPlace ℚ)} {T : ℝ} {a b : Row K X}

theorem Square.exists_stitch
    {V : a.I → Sb X} {m : a.I → ℝ} {U : b.I → Sb X} {n : b.I → ℝ}
    {E : a.I → b.I → Sb X} {w : a.I → b.I → ℝ}
    (h : Square (len C).sb V m U n E w ε)
    (ha : Settled a.lay V ε) (hb : Settled b.lay U ε)
    (he : 112 * ε ≤ rapid T)
    {p : a.I × b.I → FinPlace ℚ}
    (hl : ∀ i j, 0 < w i j → Link bad T a.toPins b.toPins i j (p (i, j))) :
    ∃ s : Stitch bad T a b,
      Presents (len C) s.lay (uncurry E) (uncurry w) ε ∧ s.prime = p := by
  obtain ⟨L, hL⟩ := h.edges.exists_layout
  refine ⟨⟨L, hL.defect.trans ?_, ?_, ?_, p, ?_⟩, hL, rfl⟩
  · linarith only [he, show 0 < rapid T from Real.exp_pos _]
  · exact hL.settled.refines h.left ha (fun _ => h.le_left ..) he
  · exact hL.settled.refines h.right hb (fun _ => h.le_right ..) he
  · exact fun e hpos => hl _ _ (hpos.trans_le ((hL.block_le e).trans (h.capped ..)))

end

open Height

lemma Settled.map (h : Settled A V ε) (f : ι → κ) {W : κ → Sb X}
    (hle : ∀ i, V i ≤ W (f i)) :
    Settled (A.map f) W ε :=
  ⟨h.supported.map f hle, h.defect⟩

lemma Presents.part_lower (h : Presents (len C) A V m ε) (s : Finset ι) :
    (∑ i ∈ s, m i) - 8 * ε ≤ rk (A.split.part s) := by
  rw [Sb.rk_eq, Split.len_part_finset, sub_le_comm, ← sum_sub_distrib]
  refine le_trans ?_ h.deviation
  calc
    _ ≤ ∑ i ∈ s, |(len C).sb (A.split.block i) - m i| :=
      sum_le_sum fun _ _ => by rw [abs_sub_comm]; exact le_abs_self _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

lemma Presents.part_upper (h : Presents (len C) A V m ε)
    (hc : Capped (len C).sb V m) (s : Finset ι) :
    rk (A.split.part s) ≤ ∑ i ∈ s, m i :=
  (h.part_le s).trans (hc.sup_le (len C).isRank s)

omit [Fintype ι]

variable {B : Layout X κ} {U : κ → Sb X}

lemma Settled.part_gap (h : Settled A V ε) (s : Set ι) [Fintype s] :
    gap (part A s) (s.toFinset.sup V) ≤ 14 * ε := by
  have g : part A s ≤ s.toFinset.sup V ⊔ A.pack.mulVal := by
    simpa [part] using h.supported.push_le s.toFinset
  apply (gap_mono_left g _).trans
  rw [sup_comm, gap_sup_right_of_le _ le_rfl, gap]
  exact (sub_le_self _ ((len C).sb_nonneg _)).trans
    ((A.pack.mulVal_le_defect (len C)).trans h.defect)

lemma Settled.intersection (h : Settled A V ε) (h' : Settled B U ε)
    (s : Set ι) (t : Set κ) [Fintype s] [Fintype t] :
    rk (part A s ⊓ part B t) ≤ rk (s.toFinset.sup V ⊓ t.toFinset.sup U) + 28 * ε := by
  rw [← sub_le_iff_le_add', show (28 : ℝ) = 14 + 14 by norm_num, add_mul]
  refine le_trans ?_ (add_le_add (h.part_gap s) (h'.part_gap t))
  refine le_trans (le_add_of_nonneg_of_le (gap_nonneg ..) ?_) (gap_sup_add_gap_inf ..)
  rw [gap_eq]
  exact sub_le_sub (rk_mono le_sup_left) le_rfl

lemma Packets.Height.Batches.unmap {α β : Type} {f : ι → α} {g : κ → β}
    {s : Set α} {b δ d : ℝ}
    (h : Batches b δ d (A.map f) s (B.map g)) : Batches b δ d A (f ⁻¹' s) B := by
  intro hd
  obtain ⟨n, t, hn, hr, ht⟩ := h hd
  exact ⟨n, fun i => g ⁻¹' t i, hn, fun _ _ e => Disjoint.preimage _ (hr e), ht⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

/-!
## Batch erasure

Compare a test set in one matrix E with disjoint batches from
another matrix F. Both are compatible with a mixer with light
weights. A test set with per-row weight ratio ≤ b can be matched
by about 1/b batches from F. Each batch complements the test in
both directions with small overlap by the mixing estimate.
This transfers to settled layouts.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset Function

variable {ι κ α : Type} {Ω : Type*}

/-! ## Greedy batching -/

private lemma pick {w : ι → ℝ} {δ a : ℝ} (hw : ∀ i, w i ≤ δ) (ha : 0 ≤ a)
    (s : Finset ι) (hs : a ≤ (∑ i ∈ s, w i) + δ) :
    ∃ t ⊆ s, a - δ ≤ (∑ i ∈ t, w i) ∧ (∑ i ∈ t, w i) ≤ a := by
  classical
  obtain ⟨t, ht, hm⟩ := (s.powerset.filter (fun t => (∑ i ∈ t, w i) ≤ a)).exists_max_image
    card ⟨∅, by simp [ha]⟩
  obtain ⟨ht, hu⟩ := mem_filter.mp ht
  replace ht := mem_powerset.mp ht
  refine ⟨t, ht, ?_, hu⟩
  by_cases h : s ⊆ t
  · rw [Subset.antisymm ht h]; exact sub_le_iff_le_add.mpr hs
  obtain ⟨i, hi, hn⟩ := not_subset.mp h
  by_contra! hl
  apply (Nat.not_succ_le_self t.card)
  rw [Nat.succ_eq_add_one, ← card_insert_of_notMem hn]
  refine hm _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi ht), ?_⟩)
  rw [sum_insert hn]
  linarith only [hl, hw i]

private lemma greedy {w : ι → ℝ} {δ a : ℝ} (hw : ∀ i, w i ≤ δ) (ha : 0 ≤ a)
    (n : ℕ) (s : Finset ι) (hs : n * a ≤ (∑ i ∈ s, w i) + δ) :
    ∃ t : Fin n → Finset ι, Pairwise (onFun Disjoint t) ∧
      ∀ j, t j ⊆ s ∧ a - δ ≤ (∑ i ∈ t j, w i) ∧ (∑ i ∈ t j, w i) ≤ a := by
  classical
  induction n generalizing s with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hs
    obtain ⟨t, ht, hl, hu⟩ := pick hw ha s
      ((le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) ha)).trans hs)
    obtain ⟨u, hd, hx⟩ := ih (s \ t)
      (by rw [sum_sdiff_eq_sub ht]; linarith only [hs, hu])
    refine ⟨Fin.cons t u, ?_, ?_⟩
    · have k (j) : Disjoint t (u j) := disjoint_sdiff.mono_right (hx j).1
      intro i j e
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (e rfl).elim
      · exact k _
      · exact (k _).symm
      · exact hd (fun h => e (congrArg Fin.succ h))
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨ht, hl, hu⟩
      | succ j => exact ⟨(hx j).1.trans sdiff_subset, (hx j).2⟩

lemma Light.batches [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {δ m b : ℝ} {w : ι → ℝ} {v : κ → ℝ} (hw : Light δ m w) (hv : Light δ m v)
    (hb : 0 < b) (s : Finset ι) (hs : s.sum w ≤ b * m / 2) :
    ∃ t : Fin ⌈1/b⌉₊ → Finset κ, Pairwise (onFun Disjoint t) ∧
      ∀ i, s.sum w + (t i)ᶜ.sum v ≤ m + 3 * δ * m ∧
        sᶜ.sum w + (t i).sum v ≤ m + 3 * δ * m := by
  let n := ⌈1/b⌉₊
  have hw' := (abs_le.mp hw.total).2
  have hv' := abs_le.mp hv.total
  have ha : 0 ≤ s.sum w := sum_nonneg fun _ _ => hw.nonneg _
  have hd := mul_nonneg hw.error_nonneg hw.pos.le
  have h : n * s.sum w ≤ m + δ * m := by
    rcases le_total 1 (1/b) with h | h
    · have k : (n:ℝ) ≤ 2 / b := by
        have k : (n:ℝ) < 1 / b + 1 := Nat.ceil_lt_add_one (zero_le_one.trans h)
        rw [show (2:ℝ) = 1 + 1 by norm_num, add_div]
        linarith only [k, h]
      calc
        _ ≤ (2/b) * (b*m/2) := mul_le_mul k hs ha (by positivity)
        _ = m := by field_simp
        _ ≤ _ := le_add_of_nonneg_right hd
    · have k : n ≤ 1 := Nat.ceil_le.mpr (by rwa [Nat.cast_one])
      calc
        _ ≤ s.sum w := mul_le_of_le_one_left ha (by exact_mod_cast k)
        _ ≤ ∑ i, w i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hw.nonneg _
        _ ≤ _ := by linarith only [hw']
  have hv2 (j) : v j ≤ 2 * δ * m := by linarith only [hv.small j, hd]
  obtain ⟨t, ht, hz⟩ := greedy hv2 ha n univ (by linarith only [h, hv'.1])
  refine ⟨t, ht, fun i => ⟨?_, ?_⟩⟩
  · linarith only [(hz i).2.1, sum_add_sum_compl (t i) v, hv'.2]
  · linarith only [(hz i).2.2, sum_add_sum_compl s w, hw', hd]

variable [Fintype ι] {ε δ : ℝ} {m : ι → ℝ}
variable {w : ι → κ → ℝ} {v : ι → α → ℝ} {x y : Set Ω}

lemma Mixer.Compatible.intersection
    {L : Type*} [Lattice L] [BoundedOrder L] {r : L → ℝ} (hr : IsRank r)
    {M : Mixer Ω r m ε} {E : ι → κ → L} {F : ι → α → L}
    (he : M.Compatible x E w) (hf : M.Compatible y F v) (hd : Disjoint x y)
    (s : ι → Finset κ) (t : ι → Finset α)
    {e : ι → ℝ} (he0 : 0 ≤ e)
    (h : ∀ i, (s i).sum (w i) + (t i).sum (v i) ≤ m i + e i) :
    r ((univ.sup fun i => (s i).sup (E i)) ⊓ (univ.sup fun i => (t i).sup (F i))) ≤
      3 * ε + ∑ i, e i := by
  let a i := (s i).sum (w i)
  let b i := (t i).sum (v i)
  have k (i) :
      min (m i) (a i) + min (m i) (b i) ≤ min (m i) (a i + b i) + e i := by
    apply (add_le_add (min_le_right ..) (min_le_right ..)).trans
    rw [← min_add_add_right]
    exact le_min (h i) (le_add_of_nonneg_right (he0 i))
  have k' := sum_le_sum (s := univ) fun i _ => k i
  unfold a b at k'
  rw [sum_add_distrib, sum_add_distrib] at k'
  have g := hr.modular (univ.sup fun i => (s i).sup (E i)) (univ.sup fun i => (t i).sup (F i))
  rw [← Finset.sup_sup, show (fun i => (s i).sup (E i)) ⊔ (fun i => (t i).sup (F i)) =
    fun i => (s i).sup (E i) ⊔ (t i).sup (F i) from rfl] at g
  linarith only [g, k', (abs_le.mp (he.estimate s)).2, (abs_le.mp (hf.estimate t)).2,
    (abs_le.mp (he.estimate_pair hf hd s t)).1]

open Packets.Height

private def pairs (s : ι → Finset κ) : Set (ι × κ) :=
  {p | p.2 ∈ s p.1}

private lemma sup_pairs {L : Type*} [SemilatticeSup L] [OrderBot L]
    (s : ι → Finset κ) [Fintype (pairs s)] (E : ι → κ → L) :
    (pairs s).toFinset.sup (uncurry E) = univ.sup fun i => (s i).sup (E i) := by
  refine le_antisymm (Finset.sup_le ?_) (Finset.sup_le ?_)
  · intro p hp
    have h := Set.mem_toFinset.mp hp
    exact le_sup_of_le (mem_univ p.1) (le_sup (f := E p.1) (h : p.2 ∈ s p.1))
  · exact fun i _ => Finset.sup_le fun j hj =>
      le_sup (f := uncurry E) (Set.mem_toFinset.mpr (show (i,j) ∈ pairs s from hj))

theorem batches_of_compatible
    {C : Ac.{0}} [Abel C] [Measured C] {X : C}
    [Fintype κ] [Fintype α]
    {M : Mixer Ω ((len C).sb (X := X)) m ε}
    {E : ι → κ → Sb X} {F : ι → α → Sb X}
    (he : M.Compatible x E w) (hf : M.Compatible y F v) (hd : Disjoint x y)
    (hw : ∀ i, Light δ (m i) (w i)) (hv : ∀ i, Light δ (m i) (v i))
    {e : Layout X (ι × κ)} {f : Layout X (ι × α)}
    (hle : Settled e (uncurry E) ε) (hlf : Settled f (uncurry F) ε)
    {B d η : ℝ} (hb : 0 < B)
    {S : Set (ι × κ)}
    (hs : ∀ i (s : Finset κ), (∀ j ∈ s, (i, j) ∈ S) → s.sum (w i) ≤ B*d * m i / 2)
    (herr : 31 * ε + 3 * δ * ∑ i, m i ≤ η) :
    Batches B η d e S f := by
  classical
  intro hp
  have pos := mul_pos hb hp
  let s (i) := ({j | (i, j) ∈ S} : Finset κ)
  have eq : S = pairs s := by ext; simp [pairs, s]
  choose t td ht using fun i => (hw i).batches (hv i) pos (s i)
    (hs i _ fun _ hj => (mem_filter.mp hj).2)
  refine ⟨_, fun k => pairs (fun i => t i k), ?_, ?_, ?_⟩
  · rw [mul_comm, ← div_le_iff₀ pos]
    exact Nat.le_ceil _
  · intro k l h
    exact Set.disjoint_left.mpr fun p hk hl =>
      Finset.disjoint_left.mp (td p.1 h) (hk : p.2 ∈ _) hl
  have aux (u : ι → Finset κ) (z : ι → Finset α)
      (h : ∀ i, (u i).sum (w i) + (z i).sum (v i) ≤ m i + 3 * δ * m i) :
      rk (part e (pairs u) ⊓ part f (pairs z)) ≤ η := by
    apply (hle.intersection hlf (pairs u) (pairs z)).trans
    rw [sup_pairs, sup_pairs]
    have h0 (i) : 0 ≤ 3 * δ * m i :=
      mul_nonneg (mul_nonneg (by norm_num) (hw i).error_nonneg) (hw i).pos.le
    refine (add_le_add (he.intersection (len C).isRank hf hd u z h0 h) le_rfl).trans ?_
    rw [← mul_sum]
    linarith only [herr]
  intro k
  rw [eq]
  constructor
  · rw [show (pairs fun i => t i k)ᶜ = pairs fun i => (t i k)ᶜ from
      Set.ext fun _ => mem_compl.symm]
    exact aux _ _ fun i => (ht i k).1
  · rw [show (pairs s)ᶜ = pairs fun i => (s i)ᶜ from Set.ext fun _ => mem_compl.symm]
    exact aux _ _ fun i => (ht i k).2

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
