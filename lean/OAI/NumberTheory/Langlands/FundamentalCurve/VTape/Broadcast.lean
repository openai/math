module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Station
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Deletion
public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-! Relaxation of slots into broadcasting cells. -/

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

def broadcast (t : VTape R G) (T : Finset ι) (p : ι → t.Seat x)
    (s : Station G ι) (r : t.Seat x) (b : Bool) : x.space.Cut :=
  s.cells.inf fun k => if b ∧ k.1 then t.test r (s.send k) else
    T.inf (fun j => t.test (p j) (s.take k j) ⊔ t.test r (s.send k))

def grid (t : VTape R G) (P : ι → ι → LProfile G)
    (s : ι → Station G ι) (p : ι → t.Seat x)
    (T U : Finset ι) (b : Bool) : x.space.Cut :=
  t.sec T p P ⊓ U.inf fun i => t.broadcast T p (s i) (p i) b

variable {t : VTape R G} {p : ι → t.Seat x}

lemma insert_grid (g : x.Emb y) {q : ι → t.Seat y}
    (hq : ∀ i ∈ T ∪ U, (p i).map g = q i) :
    g.insertA (fun A => A) (t.grid P s p T U b) = t.grid P s q T U b := by
  rw [grid, Emb.insertA_inf, insert_sec, Emb.insertA_finset_inf]
  refine congrArg₂ (· ⊓ ·) (sec_congr (fun i hi => hq i (mem_union_left _ hi))
    (fun _ _ _ _ => rfl)) (Finset.inf_congr rfl fun i hi => ?_)
  unfold broadcast
  rw [Emb.insertA_finset_inf]
  refine Finset.inf_congr rfl fun k _ => ?_
  have he := hq i (mem_union_right _ hi)
  split
  · rw [insert_test, he]
  · rw [Emb.insertA_finset_inf]
    refine Finset.inf_congr rfl fun j hj => ?_
    rw [Emb.insertA_sup, insert_test, insert_test, he, hq j (mem_union_left _ hj)]

lemma rk_grid_congr (hp : t.Whole (T ∪ U) p w) {q : ι → t.Seat y}
    (hq : t.Whole (T ∪ U) q w) (A : ι → LProfile G) :
    rk (t.grid P s p T U b ⊓ t.tests T p A) = rk (t.grid P s q T U b ⊓ t.tests T q A) := by
  obtain ⟨e, he⟩ := hp.iso hq
  rw [← rk_insert_iso _ e, Emb.insertA_inf, insert_grid _ he, insert_tests,
    tests_congr (fun i hi => he i (mem_union_left _ hi)) (fun _ _ => rfl)]

def receive (t : VTape R G) (T : Finset ι) (p : ι → t.Seat x)
    (z : Station G ι) (b : Bool) (k : Bool × ℕ) : x.space.Cut :=
  if b ∧ k.1 then ⊥ else t.tests T p (z.take k)

lemma grid_insert {u : ℝ} (hu : 0 ≤ u) (hi : i ∉ T ∪ U)
    (A : ι → LProfile G) :
    t.grid P s (t.snoc p i hu) T (insert i U) b ⊓ t.tests T (t.snoc p i hu) A =
      (tRight _).sub (t.grid P s p T U b ⊓ t.tests T p A) ⊓
      (s i).cells.inf (fun k =>
        (t.receive T p (s i) b k).boxPlus (t.kernel u ((s i).send k))) := by
  conv_lhs =>
    rw [grid, Finset.inf_insert, inf_left_comm]
    rw [← grid, inf_assoc, inf_comm]
  have hq (j) (hj : j ∈ T ∪ U) :
      (p j).map (.inl ..) = t.snoc p i hu j := (snoc_mem hi hj hu).symm
  refine congrArg₂ (· ⊓ ·) ?_ ?_
  · have ht : t.tests T (t.snoc p i hu) A =
        (Emb.inl x (t.leaf u)).insertA (fun B => B) (t.tests T p A) := by
      rw [insert_tests, tests_congr (fun j hj => hq j (mem_union_left _ hj)) (fun _ _ => rfl)]
    rw [← insert_grid _ hq, ht, ← Emb.insertA_inf, Emb.insertA_inl]
  · rw [snoc_same, broadcast]
    refine Finset.inf_congr rfl fun k _ => ?_
    unfold receive
    split
    · rw [Sb.bot_boxPlus, test_last]
    · rw [tests, Sb.finset_inf_boxPlus]
      refine Finset.inf_congr rfl fun j hj => ?_
      rw [← hq j (mem_union_left _ hj), ← insert_test, Emb.insertA_inl, test_last]
      rfl

open Function

lemma separate {F H : LProfile G} (h : Disjoint (support F) (support H)) : F + H = F ⊔ H := by
  ext z
  change F z + H z = max (F z) (H z)
  by_cases hF : F z = 0
  · rw [hF, zero_add, max_eq_right (H.nonneg z)]
  · have hH : H z = 0 := not_not.mp (Set.disjoint_left.mp h hF)
    rw [hH, add_zero, max_eq_left (F.nonneg z)]

namespace Valid

variable (h : t.Valid) {z : Station G ι} {u : ℝ}
include h

lemma kernel_beam (hg : z.Good) (hu : 0 ≤ u) (c) :
    t.kernel u (z.beam c) = c.inf (fun k => t.kernel u (z.send k)) := by
  induction c using Finset.induction_on with
  | empty => simp [Station.beam, h.kernel_zero hu]
  | insert k c hk ih =>
    have hd : Disjoint (support (z.send k)) (support (z.beam c)) := by
      refine Disjoint.mono_right (z.beam_support c) ?_
      simp only [Set.disjoint_iUnion_right]
      exact fun l hl => hg.apart (ne_of_mem_of_not_mem hl hk).symm
    have he : z.beam (insert k c) = z.send k ⊔ z.beam c :=
      (sum_insert hk).trans (separate hd)
    rw [he, t.kernel_sup h.ranks hu, ih, Finset.inf_insert]

lemma test_beam (hg : z.Good) (r : t.Seat x) (c) :
    t.test r (z.beam c) = c.inf (fun k => t.test r (z.send k)) := by
  cases r with
  | blank => simp [test]
  | put hu e =>
    simp only [test, h.kernel_beam hg hu]
    exact Emb.insertA_finset_inf ..

lemma loss_send (hu : 0 ≤ u) (hzu : z.total ≤ u) {k} (hk : k ∈ z.cells) :
    len _ (t.k.T u).gen - rk (t.kernel u (z.send k)) = t.k.mult * (z.send k).mass := by
  have hm : (z.send k).mass ≤ z.total :=
    single_le_sum (f := fun j => (z.send j).mass) (fun _ _ => LProfile.mass_nonneg _) hk
  change (t.k.T u).rank - _ = _
  rw [h.ranks.source.rank hu, h.rk_kernel hu, max_eq_left (sub_nonneg.mpr (hm.trans hzu))]
  ring

lemma rk_receive (hg : z.Good) (hu : 0 ≤ u) (hzu : z.total = u) (W : x.space.Cut)
    (U : Bool × ℕ → x.space.Cut) :
    rk ((tRight _).sub W ⊓ z.cells.inf
        (fun k => (U k).boxPlus (t.kernel u (z.send k)))) =
      ∑ k ∈ z.cells, rk (W ⊓ U k) * (t.k.mult * (z.send k).mass) := by
  have hm : (z.beam z.cells).mass = u := (z.mass_beam _).trans hzu
  have he : rk (z.cells.inf (fun k => t.kernel u (z.send k))) = 0 := by
    rw [← h.kernel_beam hg hu, h.rk_kernel hu, hm, sub_self, max_self, mul_zero]
  rw [Sb.cells_rank _ U (fun k => t.kernel u (z.send k)) W, he, mul_zero, zero_add]
  · exact sum_congr rfl fun _ hk => congrArg (_ * ·) (h.loss_send hu hzu.le hk)
  · rw [he, sub_zero, sum_congr rfl (fun _ hk => h.loss_send hu hzu.le hk), ← mul_sum]
    change t.k.mult * z.total = (t.k.T u).rank
    rw [hzu, h.ranks.source.rank hu]

lemma rk_receive_fixed (hg : z.Good) (hu : 0 ≤ u) (hzu : z.total = u)
    (W : x.space.Cut) {r : ℝ} (hr : ∀ k, rk (W ⊓ t.tests T p (z.take k)) = r) :
    rk ((tRight _).sub W ⊓ z.cells.inf
        (fun k => (t.receive T p z b k).boxPlus (t.kernel u (z.send k)))) =
      r * t.k.mult * (u - if b then z.tax else 0) := by
  rw [h.rk_receive hg hu hzu W (t.receive T p z b)]
  have he (k) : rk (W ⊓ t.receive T p z b k) * (t.k.mult * (z.send k).mass) =
      r * t.k.mult * ((z.send k).mass - if b ∧ k.1 then (z.send k).mass else 0) := by
    unfold receive
    split
    · simp
    · rw [hr]; ring
  simp_rw [he]
  rw [← mul_sum, sum_sub_distrib, ← hzu]
  cases b
  · simp [Station.total, Station.area]
  · simp [← sum_filter, Station.tax, Station.total, Station.area, Station.paid]

lemma rk_grid (hn : Network s P m) (hs : SymEdges T P)
    (hd : Disjoint T U) (hp : t.Whole (T ∪ U) p w)
    (hu : ∀ i ∈ U, (s i).total = w i)
    (b : Bool) (A : ι → LProfile G)
    (ha : ∀ i ∈ U, ∀ j, Disjoint (support (A j)) (s i).band)
    {v : ι → ℝ} (hv : ∀ j ∈ T, w j - ∑ i ∈ U, m i j - (A j).mass = v j) :
    rk (t.grid P s p T U b ⊓ t.tests T p A) =
      (∏ i ∈ U, (w i - if b then (s i).tax else 0)) *
        t.rank T v P * t.k.mult ^ (T ∪ U).card := by
  induction U using Finset.induction_on generalizing x A with
  | empty =>
    rw [union_empty] at hp
    simp only [grid, Finset.inf_empty, inf_top_eq, prod_empty, one_mul, union_empty]
    exact (div_eq_iff (pow_ne_zero _ h.mult_pos.ne')).mp
      (h.rk_query hp hs (A := A) (by simpa using hv))
  | insert i U hi ih =>
    rw [disjoint_insert_right] at hd
    have hi' : i ∉ T ∪ U := notMem_union.mpr ⟨hd.1, hi⟩
    have hw := hp.nonneg
    rw [union_insert] at hw
    obtain ⟨y,q,hq⟩ := t.exists_whole (fun j hj => hw j (mem_insert_of_mem hj))
    have hw' := hw i (mem_insert_self ..)
    have hp' := hq.snoc hi' hw'
    rw [← union_insert] at hp'
    rw [rk_grid_congr hp hp', grid_insert hw' hi']
    let r := (∏ i ∈ U, (w i - if b then (s i).tax else 0)) *
      t.rank T v P * t.k.mult ^ (T ∪ U).card
    rw [h.rk_receive_fixed (hn.good i) hw' (hu i (mem_insert_self ..)) _ (r := r)]
    · rw [prod_insert hi, union_insert, card_insert_of_notMem hi', pow_succ]
      unfold r; ring
    intro k
    rw [inf_assoc, ← h.tests_sup]
    apply ih hd.2 hq (fun j hj => hu j (mem_insert_of_mem hj))
    · intro l hl j
      have da := ha l (mem_insert_of_mem hl) j
      have db := (hn.apart (ne_of_mem_of_not_mem hl hi).symm).mono_left
        ((hn.good i).take k j)
      rw [Set.disjoint_right] at da db ⊢
      intro x hx
      have ea := not_not.mp (da hx)
      have eb := not_not.mp (db hx)
      change ¬max (A j x) ((s i).take k j x) ≠ 0
      rw [ea, eb, max_self]; exact not_not.mpr rfl
    · intro j hj
      have dj := (ha i (mem_insert_self ..) j).mono_right ((hn.good i).take k j)
      rw [Pi.sup_apply, ← separate dj, LProfile.mass_add, hn.mass, ← hv j hj, sum_insert hi]
      ring

end Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
