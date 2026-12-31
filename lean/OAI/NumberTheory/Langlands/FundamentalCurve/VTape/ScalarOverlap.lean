module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.GridOverlap
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.TapeMatrix

/-! Projection inequalities for pure waves: pass from cells at actual widths,
then vary presentations to remove station costs. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Ctx
open Arith hiding width
open scoped Analysis.Langlands.Frobenius

open MatrixVolume
open scoped BlockNorm
variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}
variable {κ : Type}

open Finset Classical

def delta (t : VTape R G) (S : Finset ι) (k : ι → ℝ) (P : ι → ι → LProfile G)
    (i : ι) (r : ℝ) : ℝ :=
  t.vol S (k + Pi.single i r) P - t.vol S k P

variable [Fintype ι] {t : VTape R G} {i : ι} {r : ℝ} {d : ι → ℝ}

private def shaveCost (P : ι → ι → LProfile G) (N : ℕ) (j l : ι) : ℝ :=
  ((P j l).shave N).mass

omit [T2Space G] [SecondCountableTopology G] in
private lemma toward_cost (hs : SymEdges univ P) (U : Finset ι) (j : ι) :
    Tendsto (fun n => debit w U (shaveCost P n) j) atTop
      (𝓝 (w j - cost U P j)) := by
  refine tendsto_const_nhds.sub (tendsto_finsetSum U fun l _ => ?_)
  rw [← LProfile.mass_rev, hs.rev j (mem_univ _) l (mem_univ _)]
  exact LProfile.tendsto_mass_shave _

lemma Valid.overlap_actual (h : t.Valid) (hs : SymEdges univ P)
    (hc : ∀ j l, Continuous (P j l)) {A B : Finset ι} (hd : Disjoint A B)
    (hi : i ∉ A ∪ B) (hz : ∀ j ∈ A ∪ B, ∀ l ∈ A ∪ B, P j l = 0)
    (he : w = k + Pi.single i r + cost univ P)
    (hr : 0 ≤ r) (hw : r ≤ w i)
    (h0 : 0 ≤ d) (h1 : d ≤ w) (hu : ∀ j, j ∉ A ∪ B → d j = 0) :
    (∏ j ∈ A, (w j - d j)) * t.delta Aᶜ k P i r +
      (∏ j ∈ B, (w j - d j)) * t.delta Bᶜ k P i r ≤
      (∏ j ∈ A ∪ B, w j) * t.delta (A ∪ B)ᶜ k P i r +
      r * t.vol (univ.erase i) (k - d) P := by
  have tail (U : Finset ι) (j) : Tendsto (fun n => debit w U (shaveCost P n) j) atTop
      (𝓝 ((k + Pi.single i r + cost Uᶜ P : ι → ℝ) j)) := by
    convert toward_cost (w := w) hs U j using 2
    simp only [he, Pi.add_apply]
    unfold cost
    rw [← sum_add_sum_compl U]
    ring
  have ht (U : Finset ι) (c : ℝ) : Tendsto
      (fun n => c * t.rankGap P Uᶜ i r (debit w U (shaveCost P n))) atTop
      (𝓝 (c * t.delta Uᶜ k P i r)) := by
    have hs' := hs.mono (subset_univ Uᶜ)
    refine Tendsto.const_mul c (Tendsto.sub (h.tendsto_rank hs' (fun j _ => tail U j))
      (h.tendsto_rank hs' ?_))
    intro j _
    simp only [Pi.sub_apply]
    convert (tail U j).sub_const ((Pi.single i r : ι → ℝ) j) using 2
    simp only [Pi.add_apply]; ring
  have ht' : Tendsto (fun n => r * t.rank (univ.erase i)
      (fun j => w j - shaveCost P n i j - d j) P) atTop
      (𝓝 (r * t.vol (univ.erase i) (k - d) P)) := by
    refine Tendsto.const_mul r (h.tendsto_rank (hs.mono (subset_univ _)) fun j hj => ?_)
    have hj' := (mem_erase.mp hj).1
    have ha := (tail {i} j).sub_const (d j)
    have he' : ({i} : Finset ι)ᶜ = univ.erase i := by ext; simp
    simp only [debit, sum_singleton, he', Pi.add_apply, Pi.single_eq_of_ne hj', add_zero] at ha
    convert ha using 2
    rw [Pi.add_apply, Pi.sub_apply]; ring
  refine le_of_tendsto_of_tendsto' ((ht A _).add (ht B _)) ((ht _ _).add ht') fun n => ?_
  let a (j) := if j = i then r else w j
  have ha (j) : d j ≤ a j := by
    by_cases hj : j = i
    · subst j; simpa [a, hu i hi]
    · simpa [a,hj] using h1 j
  obtain ⟨s, hn, ht, htax⟩ := exists_network hc h0 ha n
  refine h.grid_overlap hn hs (h0.trans h1) hw (by simpa [a] using ht i) hd hi
    (fun j hj => ?_) htax hu hz
  simpa [a, ne_of_mem_of_not_mem hj hi] using ht j

omit [T2Space G] [SecondCountableTopology G] [Fintype ι] in
lemma Valid.vol_clip (h : t.Valid) (hs : SymEdges S P) {k' : ι → ℝ}
    (he : ∀ j ∈ S, max (k j) 0 = max (k' j) 0) :
    t.vol S k P = t.vol S k' P := by
  by_cases hp : ∀ j ∈ S, k j = k' j
  · exact vol_congr hp (fun _ _ _ _ => rfl)
  push Not at hp
  obtain ⟨j,hj,hn⟩ := hp
  have he := he j hj
  rw [h.vol_eq_zero hs hj (show k j ≤ 0 by grind),
    h.vol_eq_zero hs hj (show k' j ≤ 0 by grind)]

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h
variable {D : Sq p.dim ι} {A B : Finset ι}

private lemma small_present (hD : Herm p.alg D) {U : Finset ι}
    (hz : ∀ j ∈ U, ∀ l ∈ U, j ≠ l → D j l = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ Q, Presents p W univ Q D ∧
      ∀ j ∈ U, ∀ l, (Q j l).moment < ε ∧ (l ∈ U → Q j l = 0) := by
  let M (j l) (F : LProfile G) := j ∈ U → F.moment < ε ∧ (l ∈ U → F = 0)
  have h0 (j l) : M j l 0 := fun _ => ⟨by simpa, fun _ => rfl⟩
  rsuffices ⟨Q, hq, hm⟩ : ∃ Q, Presents p W univ Q D ∧
      ∀ j ∈ univ, ∀ l ∈ univ, M j l (Q j l)
  · exact ⟨Q,hq,fun j hj l => hm j (mem_univ j) l (mem_univ l) hj⟩
  refine Presents.choose M h.toExactWaves hD (fun j _ => h0 j j)
    (fun j _ l _ hne => ?_)
  by_cases hj : j ∈ U
  · by_cases hl : l ∈ U
    · refine ⟨0, h.zero, ?_, h0 j l, by rw [LProfile.rev_zero]; exact h0 l j⟩
      rw [LProfile.coord_zero, hz _ hl _ hj hne.symm]
    obtain ⟨F,hf,c,lt⟩ := h.onto_tiny (hD.2 j l) he
    refine ⟨F.rev, h.rev hf, ?_, fun _ => ⟨by simpa, fun _ => by contradiction⟩,
      fun _ => by contradiction⟩
    rw [LProfile.coord_rev,c,hD.1.apply l j]
  obtain ⟨F,hf,c,lt⟩ := h.onto_tiny (hD.2 l j) he
  exact ⟨F, hf, c, fun _ => by contradiction, fun _ => ⟨by simpa, fun _ => by contradiction⟩⟩

variable [ChargeTensorAPI]

private lemma overlap_nonneg (hD : Herm p.alg D) (hp : Presents p W univ P D)
    (hd : Disjoint A B) (hi : i ∉ A ∪ B)
    (hz : ∀ j ∈ A ∪ B, ∀ l ∈ A ∪ B, j ≠ l → D j l = 0)
    (hr : 0 ≤ r) (h0 : 0 ≤ d)
    (h1 : d ≤ k) (hu : ∀ j, j ∉ A ∪ B → d j = 0) :
    (∏ j ∈ A, (k j - d j)) * t.delta Aᶜ k P i r +
      (∏ j ∈ B, (k j - d j)) * t.delta Bᶜ k P i r ≤
      (∏ j ∈ A ∪ B, k j) * t.delta (A ∪ B)ᶜ k P i r +
      r * t.vol (univ.erase i) (k - d) P := by
  obtain ⟨ε,-,he,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose Q hq hm using fun n => h.small_present hD hz (he n)
  let w n := k + Pi.single i r + cost univ (Q n)
  have tw (j) (hj : j ∈ A ∪ B) : Tendsto (fun n => w n j) atTop (𝓝 (k j)) := by
    have tc : Tendsto (fun n => cost univ (Q n) j) atTop (𝓝 0) := by
      have tcell (l) : Tendsto (fun n => (Q n j l).moment) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
          (fun _ => LProfile.moment_nonneg _) (fun n => (hm n j hj l).1.le)
      simpa [cost] using tendsto_finsetSum univ (fun l _ => tcell l)
    simpa [w,ne_of_mem_of_not_mem hj hi] using tc.const_add (k j)
  have tu (U : Finset ι) (hs : U ⊆ A ∪ B) := tendsto_finsetProd U
    (fun j hj => (tw j (hs hj)).sub_const (d j))
  refine le_of_tendsto_of_tendsto'
    (((tu A subset_union_left).mul_const _).add ((tu B subset_union_right).mul_const _))
    (((tendsto_finsetProd _ tw).mul_const _).add tendsto_const_nhds) fun n => ?_
  have hw : r ≤ w n i := by
    simp only [w, Pi.add_apply, Pi.single_eq_same]
    exact (le_add_of_nonneg_left ((h0.trans h1) i)).trans (le_add_of_nonneg_right cost_nonneg)
  have hw' : d ≤ w n := fun j => (h1 j).trans <| by
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by
      rw [Pi.single_apply]; split <;> simp [hr])) cost_nonneg
  have bnd := h.overlap_actual (hq n).toSymEdges
    (fun j l => h.continuous ((hq n).wave j (mem_univ _) l (mem_univ _))) hd hi
    (fun j hj l hl => (hm n j hj l).2 hl) (k := k) rfl hr hw h0 hw' hu
  have eq (U k') : t.vol U k' (Q n) = t.vol U k' P := by
    have q' := (hq n).mono (subset_univ U)
    have p' := hp.mono (subset_univ U)
    exact h.vol_invariant _ q'.toSymEdges p'.toSymEdges q'.wave p'.wave (q'.coord_eq p')
  simpa only [delta,eq] using bnd

/-- Scalar projection inequality. -/
lemma scalar_overlap (hD : Herm p.alg D) (hp : Presents p W univ P D)
    (hd : Disjoint A B) (hi : i ∉ A ∪ B)
    (hz : ∀ j ∈ A ∪ B, ∀ l ∈ A ∪ B, j ≠ l → D j l = 0)
    (hr : 0 ≤ r) (h0 : 0 ≤ d)
    (h1 : ∀ j ∈ A ∪ B, d j ≤ k j) (hu : ∀ j, j ∉ A ∪ B → d j = 0) :
    (∏ j ∈ A, (k j - d j)) * t.delta Aᶜ k P i r +
      (∏ j ∈ B, (k j - d j)) * t.delta Bᶜ k P i r ≤
      (∏ j ∈ A ∪ B, k j) * t.delta (A ∪ B)ᶜ k P i r +
      r * t.vol (univ.erase i) (k - d) P := by
  let l (j) := max (k j) 0
  let s := max (k i + r) 0 - l i
  have hs : 0 ≤ s := sub_nonneg.mpr (max_le_max (le_add_of_nonneg_right hr) le_rfl)
  have hs' : s ≤ r := by unfold s l; grind
  have hsel (U : Finset ι) := hp.toSymEdges.mono (subset_univ U)
  have ed (U) : t.delta U l P i s = t.delta U k P i r := by
    refine congrArg₂ (· - ·) (h.vol_clip (hsel U) (fun j _ => ?_))
      (h.vol_clip (hsel U) (by simp [l]))
    by_cases he : j = i
    · simp [he,s]
    · simp [he,l]
  have ev : t.vol (univ.erase i) (l-d) P = t.vol (univ.erase i) (k-d) P :=
    h.vol_clip (hsel _) fun j _ => by
      have hj : 0 ≤ d j := h0 j
      simp only [Pi.sub_apply,l]
      grind
  have eq (j) (hj : j ∈ A ∪ B) : l j = k j := max_eq_left ((h0 j).trans (h1 j hj))
  have hl : d ≤ l := by
    intro j
    by_cases hj : j ∈ A ∪ B
    · rw [eq j hj]
      exact h1 j hj
    · rw [hu j hj]
      exact le_max_right ..
  have bnd := h.overlap_nonneg hD hp hd hi hz hs h0 hl hu
  rw [ed, ed, ed, ev, prod_congr rfl eq,
    prod_congr rfl (fun j hj => congrArg (· - d j) (eq j (mem_union_left _ hj))),
    prod_congr rfl (fun j hj => congrArg (· - d j) (eq j (mem_union_right _ hj)))] at bnd
  exact bnd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs' h.vol_nonneg))

end Model

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
