module

public import OAI.NumberTheory.Langlands.Grid.Cogrid
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Grid.CrossGrid

/-!
# Pairing criterion for a cogrid

P1 calculus:grid (finite second moments).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Grid

open Set MeasureTheory

variable {L Ω : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω L}

variable {ι κ : Type*} {F : ι → Score2 L} {H : κ → Score2 L}
  {s : Finset ι} {t : Finset κ} {S T : Score2 L}

/-- A finite sum in some binary bracketing. -/
inductive Sums (F : ι → Score2 L) : Finset ι → Score2 L → Prop
  | empty : Sums F ∅ 0
  | single (i : ι) : Sums F {i} (F i)
  | join {a b : Finset ι} {X Y : Score2 L} (d : Disjoint a b)
      (h : Sums F a X) (g : Sums F b Y) : Sums F (a.disjUnion b d) (X + Y)

namespace Sums

lemma union [DecidableEq ι] {s' : Finset ι} (hs : Sums F s S)
    (ht : Sums F s' T) (d : Disjoint s s') : Sums F (s ∪ s') (S + T) := by
  simpa [Finset.disjUnion_eq_union] using join d hs ht

lemma exists_sum (F : ι → Score2 L) (s : Finset ι) : ∃ S, Sums F s S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, empty⟩
  | insert i s hi ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨F i + S, by simpa using (single i).union hS (by simpa)⟩

private lemma pair_add (X Y T : Score2 L) :
    pairing X T + pairing Y T ≤ pairing (X + Y) T := by
  simp only [Score2.pairing_eq]
  exact Score.pair_add_le X.l2 Y.l2 T.l2

lemma pair_le (hs : Sums F s S) (T : Score2 L) :
    ∑ i ∈ s, pairing (F i) T ≤ pairing S T := by
  induction hs with
  | empty => simp
  | single => simp
  | join _ _ _ i j =>
    rw [Finset.sum_disjUnion]
    exact (add_le_add i j).trans (pair_add ..)

lemma pair_le₂ (hs : Sums F s S) (ht : Sums H t T) :
    ∑ i ∈ s, ∑ j ∈ t, pairing (F i) (H j) ≤ pairing S T := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hs.pair_le T)
  simp_rw [pairing_comm (F i)]
  exact ht.pair_le _

lemma realizes (hs : Sums F s S) {x : ι → Ω → ℝ}
    (h : ∀ i ∈ s, G.Realizes (F i).toScore (x i)) :
    G.Realizes S.toScore (fun ω => ∑ i ∈ s, x i ω) := by
  induction hs with
  | empty => simpa using G.realizes_zero
  | single i => simpa using h i (by simp)
  | join _ _ _ i j =>
    simp only [Finset.sum_disjUnion]
    exact (i (fun k m => h k (by simp [m]))).add (j (fun k m => h k (by simp [m])))

private lemma lift (hs : Sums F s S) (X : ι → Realized G)
    (h : ∀ i ∈ s, (X i).val = F i) :
    (∑ i ∈ s, X i).val = S := by
  induction hs with
  | empty => simp
  | single i => simpa using h i (by simp)
  | join _ _ _ i j =>
    rw [Finset.sum_disjUnion, Realized.val_add, i, j]
    all_goals exact fun k m => h k (by simp [m])

private lemma lift_sub (hs : Sums F s S) (X : s → Realized G)
    (h : ∀ i : s, (X i).val = F i) :
    (∑ i, X i).val = S := by
  classical
  let Y i := if h : i ∈ s then X ⟨i,h⟩ else 0
  have hy (i : s) : X i = Y i := by simp [Y, i.property]
  simp_rw [hy]
  rw [Finset.sum_coe_sort]
  exact hs.lift Y fun i m => (congrArg Realized.val (hy ⟨i,m⟩).symm).trans (h _)

theorem pair_eq₂ (hs : Sums F s S) (ht : Sums H t T)
    {x : s → Ω → ℝ} {y : t → Ω → ℝ}
    (hx : ∀ i : s, G.Realizes (F i).toScore (x i))
    (hy : ∀ j : t, G.Realizes (H j).toScore (y j)) :
    pairing S T = ∑ i ∈ s, ∑ j ∈ t, pairing (F i) (H j) := by
  let X (i : s) : Realized G := ⟨_,_, hx i⟩
  let Y (j : t) : Realized G := ⟨_,_, hy j⟩
  rw [← hs.lift_sub X (fun _ => rfl), ← ht.lift_sub Y (fun _ => rfl),
    Realized.pairing_sum, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_comm, Realized.pairing_sum, ← Finset.sum_coe_sort t]
  exact Finset.sum_congr rfl fun _ _ => pairing_comm ..

/-- Cross-pairing criterion for jointly realizing two grids. -/
theorem joint_univ [Fintype ι] [Fintype κ]
    (hs : Sums F Finset.univ S) (ht : Sums H Finset.univ T)
    {A : Grid (ι → ℝ) L} {B : Grid (κ → ℝ) L}
    (ha : A.IsCogrid (fun i => (F i).toScore)) (hb : B.IsCogrid (fun j => (H j).toScore))
    (h : pairing S T ≤ ∑ i, ∑ j, pairing (F i) (H j)) :
    ∃ K, Joint A B K := by
  let X i : Realized A := ⟨_,_, ha i⟩
  let Y j : Realized B := ⟨_,_, hb j⟩
  apply joint_of_pair (X := X) (Y := Y) ha hb
  rw [hs.lift X (fun _ _ => rfl), ht.lift Y (fun _ _ => rfl)]
  exact h

theorem joint (hs : Sums F s S) (ht : Sums H t T)
    {A : Grid (s → ℝ) L} {B : Grid (t → ℝ) L}
    (ha : A.IsCogrid (fun i => (F i).toScore)) (hb : B.IsCogrid (fun j => (H j).toScore))
    (h : pairing S T ≤ ∑ i ∈ s, ∑ j ∈ t, pairing (F i) (H j)) :
    ∃ K, Joint A B K := by
  let X i : Realized A := ⟨_,_, ha i⟩
  let Y j : Realized B := ⟨_,_, hb j⟩
  apply joint_of_pair (X := X) (Y := Y) ha hb
  rw [hs.lift_sub X (fun _ => rfl), ht.lift_sub Y (fun _ => rfl)]
  change pairing S T ≤ ∑ i : s, ∑ j : t, pairing (F i) (H j)
  rw [← Finset.sum_coe_sort s] at h
  exact h.trans_eq (Finset.sum_congr rfl fun i _ =>
    (Finset.sum_coe_sort t (fun j => pairing (F i) (H j))).symm)

private lemma pair_add' (X Y T : Score2 L) :
    pairing T X + pairing T Y ≤ pairing T (X + Y) := by
  simp_rw [pairing_comm T]
  exact pair_add ..

theorem cogrid (hs : Sums F s S)
    (h : pairing S S ≤ ∑ i ∈ s, ∑ j ∈ s, pairing (F i) (F j)) :
    Cogrid (fun i : s => (F i).toScore) := by
  induction hs with
  | empty => exact Cogrid.of_isEmpty
  | single i =>
    refine Cogrid.of_pair (F i).toScore (F i).toScore (fun ⟨j,m⟩ => ?_)
    obtain rfl := Finset.mem_singleton.mp m
    exact .inl rfl
  | @join a b X Y d x y i j =>
    simp only [Finset.sum_disjUnion, Finset.sum_add_distrib] at h
    have h' := (add_le_add (pair_add' X Y X) (pair_add' X Y Y)).trans
      ((pair_add ..).trans h)
    clear h
    have xx := x.pair_le₂ x
    have xy := x.pair_le₂ y
    have yx := y.pair_le₂ x
    have yy := y.pair_le₂ y
    obtain ⟨A,ha⟩ := i (by linarith only [h',xy,yx,yy])
    obtain ⟨B,hb⟩ := j (by linarith only [h',xy,yx,xx])
    obtain ⟨K,hk⟩ := x.joint y ha hb (by linarith only [h',yx,xx,yy])
    have : ∀ k : a.disjUnion b d, ∃ f, K.Realizes (F k).toScore f := by
      rintro ⟨k,m⟩
      rcases Finset.mem_disjUnion.mp m with m|m
      · exact ⟨_, (ha ⟨k,m⟩).fst hk⟩
      · exact ⟨_, (hb ⟨k,m⟩).snd hk⟩
    choose f hf using this
    exact Cogrid.of_realizes hf

theorem cogrid_iff [Fintype ι] (hs : Sums F Finset.univ S) :
    Cogrid (fun i => (F i).toScore) ↔
      pairing S S = ∑ i, ∑ j, pairing (F i) (F j) := by
  constructor
  · rintro ⟨G,h⟩
    exact hs.pair_eq₂ hs (fun i => h i) (fun i => h i)
  · intro e
    exact (hs.cogrid e.le).comp (fun i => ⟨i, Finset.mem_univ i⟩)

end Sums

/-- Finite families on a flat form a cogrid. -/
theorem Cogrid.of_flat {A : Type*} [Add A] [Finite ι] (f : A → Score2 L)
    (ha : ∀ x y, f (x+y) = f x + f y)
    (hp : ∀ x y z, pairing (f (x+y)) (f z) = pairing (f x) (f z) + pairing (f y) (f z))
    (v : ι → A) :
    Cogrid (fun i => (f (v i)).toScore) := by
  classical
  cases isEmpty_or_nonempty ι
  · exact Cogrid.of_isEmpty
  let := Fintype.ofFinite ι
  have key (s : Finset ι) (hs : s.Nonempty) :
      ∃ x, Sums (f ∘ v) s (f x) ∧ ∀ z,
        pairing (f x) (f z) = ∑ i ∈ s, pairing (f (v i)) (f z) := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | insert i s hi ih =>
      rcases s.eq_empty_or_nonempty with rfl | ns
      · rw [show insert i (∅ : Finset ι) = {i} by simp]
        exact ⟨v i, Sums.single (F := f ∘ v) i, by simp⟩
      · obtain ⟨x,h,g⟩ := ih ns
        refine ⟨v i + x, ?_, fun z => ?_⟩
        · rw [ha]
          simpa using (Sums.single i).union h (by simpa)
        · rw [hp,g,Finset.sum_insert hi]
  obtain ⟨x,h,g⟩ := key _ Finset.univ_nonempty
  refine h.cogrid_iff.mpr ?_
  rw [g]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_comm, g]
  exact Finset.sum_congr rfl fun _ _ => pairing_comm ..

end OAI.NumberTheory.Langlands.Grid
