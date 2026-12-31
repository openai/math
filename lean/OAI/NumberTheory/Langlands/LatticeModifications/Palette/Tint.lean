module

public import OAI.NumberTheory.Langlands.SliceLaw
public import OAI.NumberTheory.Langlands.RankHomScore

/-!
# Mesh counting: algebraic core

Throughout the reverse estimate (`rates:lower`), we count contributions
to a sum of cuts by grading with respect to a score. The grade of V
is the positive measure `G.cutLaw V`, monotone in V, total mass rk V.

Here is the algebraic mechanism behind detector quotients, simplified
to avoid having to coordinate quotient choices. We treat one tile at a
time. Suppose previous tiles requested W, this tile requests Aᵢ for
each i in a finite index set. Let G be a grading specific to this tile.
We need the grade of W ⊔ Aᵢ minus that of W to dominate the grade of Aᵢ,
up to tiny error; thus credit earned by each i on disjoint success events
is added to the rank of W. This is a `Tint` condition.

W ⊓ Aᵢ = ⊥ wouldn't be enough because grade can move in a sum. What
suffices is a cut D compatible with Aᵢ under grading, such that Aᵢ
contributes little in D, W contributes little outside D (`Tint.of_detect`);
we get this via a test on the detector row. The witness D is allowed
to live on a scratch register specific to this one i (`Tint.of_map`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open MeasureTheory Set

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
variable (G : Score L)

/-- A pair of cuts splits under the grading. -/
def Splits (D A : L) : Prop :=
  ∀ s : ℝ, G.ge s ⊓ (D ⊔ A) = (G.ge s ⊓ D) ⊔ (G.ge s ⊓ A)

/-- A contributes in full against any part of B (up to the indicated fee). -/
def Tint (B A : L) (fee : ℝ) : Prop :=
  ∀ (W : L), W ≤ B → ∀ E : Set ℝ,
    (G.cutLaw W).real E + (G.cutLaw A).real E ≤ (G.cutLaw (W ⊔ A)).real E + fee

theorem cutLaw_mono {A B : L} (h : A ≤ B) (E : Set ℝ) :
    (G.cutLaw A).real E ≤ (G.cutLaw B).real E :=
  ENNReal.toReal_mono (measure_ne_top _ _) (G.cutLaw_mono h E)

theorem cutLaw_le_add_gap (A B : L) (E : Set ℝ) :
    (G.cutLaw A).real E ≤ (G.cutLaw B).real E + gap A B := by
  apply (cutLaw_mono G (show A ≤ A ⊔ B from le_sup_left) E).trans
  rw [G.cutLaw_slice (show B ≤ A ⊔ B from le_sup_right), measureReal_add_apply]
  refine add_le_add le_rfl ((measureReal_mono (subset_univ E)).trans_eq ?_)
  rw [Score.law_real_univ, RankIcc.rk_eq, gap_eq]
  rfl

theorem cutLaw_map (f : RankHom L M) (hf : f.scale = 1) (A : L) :
    (f.mapScore G).cutLaw (f A) = G.cutLaw A := by
  apply Score.cutLaw_eq
  intro s
  rw [Score.cutLaw_real_Ici, RankHom.ge_mapScore, ← map_inf, f.rk_apply, hf, one_mul]

variable {G} {A B D : L} {fee : ℝ}

theorem Splits.law (h : Splits G D A) :
    G.cutLaw (D ⊔ A) + G.cutLaw (D ⊓ A) = G.cutLaw D + G.cutLaw A := by
  apply Measure.ext_of_Ici
  intro s
  rw [← ofReal_measureReal (μ := _ + _), ← ofReal_measureReal (μ := G.cutLaw D + _),
    measureReal_add_apply, measureReal_add_apply]
  simp only [Score.cutLaw_real_Ici, h s]
  rw [show G.ge s ⊓ (D ⊓ A) = (G.ge s ⊓ D) ⊓ (G.ge s ⊓ A) by
    rw [inf_assoc, inf_left_comm D, ← inf_assoc _ (G.ge s), inf_idem],
    rk_sup_add_rk_inf]

omit [CutOK L] in
theorem Splits.of_between (h : Splits G D A) {T : L} (hb : A ⊓ D ≤ T) (ht : T ≤ D) :
    Splits G T A := by
  have hd : (T ⊔ A) ⊓ D = T := by rw [sup_inf_assoc_of_le _ ht, sup_eq_left.mpr hb]
  intro s
  calc
    _ = (T ⊔ A) ⊓ (G.ge s ⊓ (D ⊔ A)) := by
      rw [inf_left_comm, inf_eq_left.mpr (sup_le_sup_right ht _)]
    _ = _ := by
      rw [h s, ← inf_sup_assoc_of_le _ (inf_le_right.trans le_sup_right), inf_left_comm, hd]

theorem Tint.of_detect (h : Splits G D A) (hc : gap B D + rk (D ⊓ A) ≤ fee) :
    Tint G B A fee := by
  intro W hw E
  let T := (W ⊓ D) ⊔ (A ⊓ D)
  have ht : T ≤ D := sup_le inf_le_right inf_le_right
  have hs := (h.of_between le_sup_right ht).law
  have hs' := congrArg (fun μ : Measure ℝ => μ.real E) hs
  rw [measureReal_add_apply, measureReal_add_apply] at hs'
  have hu : T ⊔ A ≤ W ⊔ A := sup_le (sup_le
    (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)) le_sup_right
  have hk := cutLaw_le_add_gap G W T E
  have hg : gap W T ≤ gap B D := by
    refine (gap_anti_right (show W ⊓ D ≤ T from le_sup_left) W).trans ?_
    rw [gap, ← inf_assoc, inf_idem]
    exact gap_mono_left hw D
  have hr : (G.cutLaw (T ⊓ A)).real E ≤ rk (D ⊓ A) := by
    rw [← G.cutLaw_real_univ]
    exact (cutLaw_mono G (inf_le_inf_right _ ht) E).trans (measureReal_mono (subset_univ E))
  linarith only [hc, hs', hk, hg, hr, cutLaw_mono G hu E]

theorem Tint.of_map (f : RankHom L M) (hf : f.scale = 1)
    (h : Tint (f.mapScore G) (f B) (f A) fee) : Tint G B A fee := by
  intro W hw E
  have := h (f W) (f.monotone hw) E
  rwa [← map_sup, cutLaw_map _ _ hf, cutLaw_map _ _ hf, cutLaw_map _ _ hf] at this

theorem Tint.bot (h : 0 ≤ fee) : Tint G ⊥ A fee := by
  intro W hw E
  simp [le_bot_iff.mp hw, h]

theorem Tint.mono_fee {fee' : ℝ} (h : Tint G B A fee) (he : fee ≤ fee') :
    Tint G B A fee' := fun W hw E ↦ (h W hw E).trans (add_le_add le_rfl he)

/-! ## Collecting tiles -/

variable {X : Type*}

/-- Yield from a tile with previous requests in B. -/
def Yield (a : X → L) (I : Set X) (B : L) (q : ℝ) : Prop :=
  ∃ (G : Score L) (e : X → Set ℝ) (fee : ℝ),
    I.PairwiseDisjoint e ∧
    ∀ i ∈ I, Tint G B (a i) fee ∧ MeasurableSet (e i) ∧
      q + fee ≤ (G.cutLaw (a i)).real (e i)

theorem Yield.credit {a : X → L} {I : Set X} {B W V : L} {q : ℝ}
    (h : Yield a I B q) (hwb : W ≤ B) (hw : W ≤ V)
    (s : Finset X) (hs : ↑s ⊆ I) (hv : ∀ i ∈ s, a i ≤ V) :
    s.card * q ≤ rk V - rk W := by
  obtain ⟨G, e, fee, hd, hy⟩ := h
  calc
    _ = ∑ _i ∈ s, q := by simp
    _ ≤ ∑ i ∈ s, (G.slice hw).law.real (e i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨ht, -, he⟩ := hy i (hs hi)
      have hm := cutLaw_mono G (sup_le hw (hv i hi)) (e i)
      rw [G.cutLaw_slice hw, measureReal_add_apply] at hm
      linarith only [ht W hwb (e i), hm, he]
    _ ≤ (G.slice hw).law.real univ := by
      rw [← measureReal_biUnion_finset (hd.subset hs) (fun i hi => (hy i (hs hi)).2.1)]
      exact measureReal_mono (subset_univ _)
    _ = _ := by rw [Score.law_real_univ, RankIcc.rk_eq]; rfl

/-- Every i belongs to some "tile" with a certified yield. -/
theorem harvest [Fintype X] (a : X → L) {q : ℝ}
    (h : ∀ i, ∃ I : Set X, i ∈ I ∧ Yield a I (⨆ j ∉ I, a j) q) :
    Fintype.card X * q ≤ rk (⨆ i, a i) := by
  classical
  suffices ∀ s : Finset X, s.card * q ≤ rk (⨆ i ∈ s, a i) by simpa using this Finset.univ
  intro s
  induction s using Finset.strongInductionOn with | _ s ih =>
    obtain he | ⟨i, hi⟩ := s.eq_empty_or_nonempty
    · simp [he]
    obtain ⟨I, hiI, hy⟩ := h i
    let t := s.filter (· ∈ I)
    have ht : t ⊆ s := Finset.filter_subset _ _
    have ht' : ↑t ⊆ I := fun _ hj ↦ (Finset.mem_filter.mp hj).2
    have ih' := ih (s \ t) (Finset.sdiff_ssubset ht ⟨i, Finset.mem_filter.mpr ⟨hi, hiI⟩⟩)
    rw [← Finset.card_sdiff_add_card_eq_card ht, Nat.cast_add, add_mul]
    refine (add_le_add ih' le_rfl).trans ?_
    rw [← le_sub_iff_add_le']
    refine hy.credit ?_ ?_ t ht' (fun j hj ↦ le_iSup₂_of_le j (ht hj) le_rfl)
    · refine iSup₂_le fun j hj ↦ ?_
      obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj
      exact le_iSup₂_of_le j (fun h ↦ hjt (Finset.mem_filter.mpr ⟨hjs, h⟩)) le_rfl
    · exact iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.sdiff_subset hj) le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Palette
