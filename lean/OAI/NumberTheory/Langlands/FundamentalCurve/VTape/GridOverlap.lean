module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Broadcast

/-! Overlap after projection, via cell bounds. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup Finset Classical
open scoped Ac

variable {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [Arith.Compatible R]

open Ctx
variable {x y : Ctx R.Bundle}
variable {T U : Finset ι} {P : ι → ι → LProfile G} {w : ι → ℝ}
variable {s : ι → Station G ι} {m : ι → ι → ℝ} {i : ι} {b : Bool}

def debit (w : ι → ℝ) (U : Finset ι) (m : ι → ι → ℝ) (j : ι) : ℝ :=
  w j - ∑ i ∈ U, m i j

def rankGap (t : VTape R G) (P : ι → ι → LProfile G) (T : Finset ι)
    (i : ι) (r : ℝ) (w : ι → ℝ) : ℝ :=
  t.rank T w P - t.rank T (w - Pi.single i r) P

namespace Valid

variable {t : VTape R G} (h : t.Valid)
include h
variable {p : ι → t.Seat x}

lemma gap_grid (hn : Network s P m) (hs : SymEdges T P)
    (hd : Disjoint T U) (hp : t.Whole (T ∪ U) p w)
    (hu : ∀ i ∈ U, (s i).total = w i) (hi : i ∈ T) (b : Bool) :
    gap (t.grid P s p T U b) (t.test (p i) (s i).full) =
      (∏ i ∈ U, (w i - if b then (s i).tax else 0)) *
      t.rankGap P T i (s i).total (debit w U m) * t.k.mult ^ (T ∪ U).card := by
  have hd0 (j) : Disjoint (Function.support (↑(0 : LProfile G) : TimeGroup G → ℝ)) (s j).band :=
    Set.disjoint_left.mpr fun _ hx => (hx rfl).elim
  have h1 := h.rk_grid hn hs hd hp hu b (fun _ => 0) (fun j _ _ => hd0 j)
    (v := debit w U m) (fun _ _ => by rw [LProfile.mass_zero, sub_zero]; rfl)
  let A (j) := if j = i then (s i).full else 0
  have he : t.tests T p A = t.test (p i) (s i).full := by
    apply le_antisymm
    · exact (tests_le (A := A) hi).trans (by simp [A])
    · refine le_tests.mpr fun j _ => ?_
      by_cases hj : j = i <;> simp [A, hj, h.test_zero]
  have ha (j) (hj : j ∈ U) (l) : Disjoint (Function.support (A l)) (s j).band := by
    unfold A; split
    · have hij : i ≠ j := fun eq => Finset.disjoint_left.mp hd hi (eq.symm ▸ hj)
      exact (hn.apart hij).mono_left ((hn.good i).support _)
    · exact hd0 j
  have hv (j) (_ : j ∈ T) :
      w j - ∑ l ∈ U, m l j - (A j).mass = (debit w U m - Pi.single i (s i).total : ι → ℝ) j := by
    by_cases hj : j = i <;> simp [hj, A, debit, Station.full, Station.total, Station.mass_beam]
  rw [h.tests_top (fun _ _ => rfl), inf_top_eq] at h1
  rw [gap, h1, ← he, h.rk_grid hn hs hd hp hu b A ha hv, rankGap]; ring

lemma grid_fee (hn : Network s P m) (hi : i ∈ U) :
    t.grid P s p T U true ≤ t.test (p i) (s i).fee := by
  refine le_trans inf_le_right ((Finset.inf_le hi).trans ?_)
  rw [Station.fee, h.test_beam (hn.good i)]
  refine Finset.le_inf fun k hk => ?_
  obtain ⟨hk, hb⟩ := mem_filter.mp hk
  exact (Finset.inf_le hk).trans (by simp [hb])

variable [Fintype ι]

private lemma grid_mono (hn : Network s P m) (hp : t.Whole univ p w) (hs : T ⊆ U) :
    t.grid P s p Tᶜ T b ≤ t.grid P s p Uᶜ U false := by
  have hs' : Uᶜ ⊆ Tᶜ := compl_le_compl hs
  refine le_inf (inf_le_left.trans (le_sec.mpr fun _ hi _ hj => sec_le (hs' hi) (hs' hj)))
    (Finset.le_inf fun i hi => Finset.le_inf fun k hk => ?_)
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  refine Finset.le_inf fun j hj => ?_
  by_cases ht : i ∈ T
  · refine le_trans inf_le_right ((Finset.inf_le ht).trans ?_)
    refine (Finset.inf_le hk).trans ?_
    split
    · exact le_sup_right
    · exact Finset.inf_le (hs' hj)
  · have hne : (p j).pos ≠ (p i).pos :=
      fun e => (mem_compl.mp hj) ((hp.inj (mem_univ j) (mem_univ i) e).symm ▸ hi)
    exact le_trans inf_le_left <| (sec_le (mem_compl.mpr ht) (hs' hj)).trans
      (h.edge_le _ _ hne (hn.rect i k j))

private lemma overlap_bound (hn : Network s P m) (hs : SymEdges univ P)
    (hp : t.Whole (univ.erase i) p w) (hw : 0 ≤ w i) (hlen : (s i).total ≤ w i)
    (q : ι → t.Seat (x.pair (t.leaf (w i)))) (hq : q = t.snoc p i hw)
    (J Z : (x.pair (t.leaf (w i))).space.Cut) (hJ : J = t.test (q i) (s i).full)
    (he : ∀ j l, Z ≤ t.edge (q j) (q l) (P j l) ⊔ J)
    (hf : ∀ j, Z ≤ t.test (q j) (s j).fee ⊔ J) :
    gap Z J ≤ (s i).total *
      t.rank (univ.erase i) (fun j => w j - m i j - (s j).tax) P *
      t.k.mult ^ (univ : Finset ι).card := by
  let S := univ.erase i
  let A (k) (j) := (s i).take k j ⊔ (s j).fee
  let V (k) := t.kernel (w i) ((s i).send k)
  have hj : J = (tLeft x.space.gen).sub ((s i).cells.inf V) := by
    rw [hJ, hq, snoc_same, test_last, Station.full, h.kernel_beam (hn.good i) hw]
  have hc (k) (hk : k ∈ (s i).cells) :
      Z ≤ (t.query S p P (A k)).boxPlus (V k) := by
    have hle : J ≤ (tLeft _).sub (V k) := by
      rw [hj]
      exact (tLeft _).sub_mono (Finset.inf_le hk)
    have eq (j) (mj : j ∈ S) : q j = (p j).map (.inl ..) :=
      hq ▸ snoc_mem (notMem_erase _ _) mj hw
    simp only [query, sec, tests, A, h.test_sup, Sb.inf_boxPlus, Sb.finset_inf_boxPlus]
    refine le_inf (Finset.le_inf fun j mj => Finset.le_inf fun l ml => ?_)
      (Finset.le_inf fun j mj => le_inf ?_ ?_)
    · refine (he j l).trans ?_
      rw [eq j mj, eq l ml, ← insert_edge, Emb.insertA_inl]
      exact sup_le_sup_left hle _
    · have hne : (q j).pos ≠ (q i).pos := by
        rw [eq j mj, hq, snoc_same, pos_last, Seat.pos_map]
        cases (p j).pos <;> simp [Emb.inl]
      refine (he i j).trans (sup_le ((h.edge_le _ _ hne (hn.rect i k j)).trans ?_)
        (hle.trans le_sup_right))
      rw [eq j mj, ← insert_test, Emb.insertA_inl, hq, snoc_same, test_last]
      exact le_rfl
    · refine (hf j).trans ?_
      rw [eq j mj, ← insert_test, Emb.insertA_inl]
      exact sup_le_sup_left hle _
  let v j := w j - m i j - (s j).tax
  have hr (k) : rk (t.query S p P (A k)) = t.rank S v P * t.k.mult ^ S.card := by
    apply (div_eq_iff (pow_ne_zero _ h.mult_pos.ne')).mp
    refine h.rk_query hp (hs.mono (subset_univ _)) fun j mj => ?_
    have hd := (hn.apart (mem_erase.mp mj).1.symm).mono ((hn.good i).take k j)
      ((hn.good j).support (s j).paid)
    unfold A; rw [Station.fee, ← separate hd, LProfile.mass_add, hn.mass, (s j).mass_beam]
    unfold v Station.tax; ring
  rw [hj]
  refine (Sb.cells_upper _ (fun k => t.query S p P (A k)) V hc).trans ?_
  rw [sum_congr rfl (fun k hk => congrArg₂ (· * ·) (hr k) (h.loss_send hw hlen hk)),
    ← mul_sum, ← mul_sum]
  change _ * (_ * (s i).total) ≤ (s i).total * t.rank S v P * _
  have hcard : (univ : Finset ι).card = S.card + 1 :=
    (card_erase_add_one (mem_univ i)).symm
  rw [hcard, pow_succ]
  exact le_of_eq (by ring)

lemma test_mass_zero {F : LProfile G} (r : t.Seat x) (hm : F.mass = 0) :
    t.test r F = ⊤ := by
  cases r with
  | blank => rfl
  | @put u hu e =>
    have he : t.kernel u F = ⊤ := by
      apply eq_of_le_of_rk_ge le_top
      rw [h.rk_kernel hu, hm, sub_zero, max_eq_left hu, Sb.rk_top]
      exact (h.ranks.source.rank hu).le
    rw [test, he, Emb.insertA_top]

omit h in
private lemma project {α : Type} [Lattice α] [Ranked α] {A B C : α}
    (ha : A ≤ C) (hb : B ≤ C) (J : α) :
    gap A J + gap B J ≤ gap C J + gap ((A ⊔ J) ⊓ (B ⊔ J)) J := by
  have hsum : rk ((A ⊔ J) ⊔ (B ⊔ J)) ≤ rk (C ⊔ J) :=
    rk_mono (sup_le (sup_le_sup ha le_rfl) (sup_le_sup hb le_rfl))
  simp only [gap_eq, sup_eq_left.mpr
    (show J ≤ (A ⊔ J) ⊓ (B ⊔ J) from le_inf le_sup_right le_sup_right)]
  linarith [rk_sup_add_rk_inf (A ⊔ J) (B ⊔ J)]

lemma grid_overlap (hn : Network s P m) (hs : SymEdges univ P)
    (hw : ∀ j, 0 ≤ w j) {r : ℝ} (hr : r ≤ w i) (ht : (s i).total = r)
    {A B : Finset ι} (hd : Disjoint A B) (hi : i ∉ A ∪ B)
    (hw' : ∀ j ∈ A ∪ B, (s j).total = w j)
    {d : ι → ℝ} (htax : ∀ j, (s j).tax = d j) (hc : ∀ j, j ∉ A ∪ B → d j = 0)
    (hz : ∀ j ∈ A ∪ B, ∀ l ∈ A ∪ B, P j l = 0) :
    (∏ j ∈ A, (w j - d j)) * t.rankGap P Aᶜ i r (debit w A m) +
      (∏ j ∈ B, (w j - d j)) * t.rankGap P Bᶜ i r (debit w B m) ≤
      (∏ j ∈ A ∪ B, w j) * t.rankGap P (A ∪ B)ᶜ i r (debit w (A ∪ B) m) +
      r * t.rank (univ.erase i) (fun j => w j - m i j - d j) P := by
  obtain ⟨x,p,hp⟩ := t.exists_whole (S := univ.erase i) (fun j _ => hw j)
  let q := t.snoc p i (hw i)
  have hq : t.Whole univ q w := by
    simpa using hp.snoc (notMem_erase _ _) (hw i)
  let J := t.test (q i) (s i).full
  let Z := (t.grid P s q Aᶜ A true ⊔ J) ⊓ (t.grid P s q Bᶜ B true ⊔ J)
  have ee (j l) : Z ≤ t.edge (q j) (q l) (P j l) ⊔ J := by
    by_cases h1 : j ∉ A ∧ l ∉ A
    · exact inf_le_left.trans <| sup_le_sup (inf_le_left.trans
        (sec_le (mem_compl.mpr h1.1) (mem_compl.mpr h1.2))) le_rfl
    by_cases h2 : j ∉ B ∧ l ∉ B
    · exact inf_le_right.trans <| sup_le_sup (inf_le_left.trans
        (sec_le (mem_compl.mpr h2.1) (mem_compl.mpr h2.2))) le_rfl
    have dj : j ∈ A → j ∉ B := fun h => Finset.disjoint_left.mp hd h
    have dl : l ∈ A → l ∉ B := fun h => Finset.disjoint_left.mp hd h
    rw [hz j (by rw [mem_union]; tauto) l (by rw [mem_union]; tauto), h.edge_zero]
    exact le_top.trans le_sup_left
  have ff (j) : Z ≤ t.test (q j) (s j).fee ⊔ J := by
    by_cases ha : j ∈ A
    · exact inf_le_left.trans <| sup_le_sup (h.grid_fee hn ha) le_rfl
    by_cases hb : j ∈ B
    · exact inf_le_right.trans <| sup_le_sup (h.grid_fee hn hb) le_rfl
    have hm : (s j).fee.mass = 0 :=
      ((s j).mass_beam _).trans <| (htax j).trans <| hc j (notMem_union.mpr ⟨ha,hb⟩)
    rw [h.test_mass_zero _ hm]
    exact le_top.trans le_sup_left
  have lt := (project (h.grid_mono (b := true) hn hq subset_union_left)
    (h.grid_mono (b := true) hn hq subset_union_right) J).trans (add_le_add le_rfl
      (h.overlap_bound hn hs hp _ (ht.trans_le hr) q rfl J Z rfl ee ff))
  have comp (X : Finset ι) : Xᶜ ∪ X = univ := by ext; simp; tauto
  have g (U) (hu : U ⊆ A ∪ B) := h.gap_grid (T := Uᶜ) (U := U) hn
    (hs.mono (subset_univ _)) disjoint_compl_left (p := q)
    (by rw [comp]; exact hq) (fun j hj => hw' j (hu hj))
    (mem_compl.mpr (fun h => hi (hu h)))
  unfold J at lt
  rw [g A subset_union_left, g B subset_union_right, g _ Subset.rfl] at lt
  apply le_of_mul_le_mul_right _ (pow_pos h.mult_pos (univ : Finset ι).card)
  rw [add_mul, add_mul]
  simp only [comp] at lt
  simpa [htax,ht] using lt

end Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
