module

public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic

/-!
# Breaking the unit interval at finitely many semialgebraic marks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open Geo

/-- Scan a finite set of marks from left to right, between zero and one. -/
def tick (s : Set ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => sInf (insert 1 (s ∩ Ioi (tick s n)))

variable {s : Set ℝ}

lemma tick_spec (hs : s.Finite) (n) :
    IsLeast (insert 1 (s ∩ Ioi (tick s n))) (tick s (n+1)) := by
  rw [tick]
  have hf : (insert 1 (s ∩ Ioi (tick s n))).Finite := (hs.inter_of_left _).insert _
  exact ⟨Nonempty.csInf_mem (insert_nonempty ..) hf, fun _ => csInf_le hf.bddBelow⟩

lemma tick_le (hs : s.Finite) : ∀ n, tick s n ≤ 1
  | 0 => zero_le_one
  | n+1 => (tick_spec hs n).2 (.inl rfl)

lemma tick_mono (hs : s.Finite) : Monotone (tick s) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases (tick_spec hs n).1 with e|⟨_, h⟩
  · exact (tick_le hs n).trans_eq e.symm
  · exact (show _ < _ from h).le

lemma tick_nonneg (hs : s.Finite) (n) : 0 ≤ tick s n := tick_mono hs (Nat.zero_le n)

lemma tick_last (hs : s.Finite) {d} (hd : s.ncard < d) : tick s d = 1 := by
  apply (tick_le hs d).eq_or_lt.resolve_right
  intro hd'
  have H (i : Fin d) : tick s (i.val+1) ∈ s ∩ Ioi (tick s i.val) :=
    (tick_spec hs i.val).1.resolve_left
      ((tick_mono hs (Nat.succ_le_of_lt i.isLt)).trans_lt hd').ne
  have hm : StrictMono (fun i : Fin d => tick s (i.val+1)) := fun i j h =>
    (tick_mono hs (Nat.succ_le_of_lt h)).trans_lt (H j).2
  have := ncard_le_ncard_of_injOn (s := univ) _ (fun i _ => (H i).1) hm.injective.injOn hs
  exact hd.not_ge (by simpa using this)

lemma tick_cross (hs : s.Finite) {d} (hd : s.ncard < d) {z} (hz : z ∈ Ioo 0 1) :
    ∃ i : Fin d, z ∈ Ioc (tick s i.val) (tick s (i.val+1)) := by
  by_contra! h
  have hn (i) (hi : i ≤ d) : tick s i < z := by
    induction i with
    | zero => exact hz.1
    | succ i ih =>
      by_contra! e
      exact h ⟨i, hi⟩ ⟨ih (by omega), e⟩
  exact (hn d le_rfl).not_ge (by rw [tick_last hs hd]; exact hz.2.le)

lemma tick_free (hs : s.Finite) {n z} (hz : z ∈ Ioo (tick s n) (tick s (n+1))) :
    z ∉ s :=
  fun h => hz.2.not_ge ((tick_spec hs n).2 (.inr ⟨h, hz.1⟩))

variable {K : Set ℝ} {X : Type*} [SACoord X]

lemma sa_tick {s : X → Set ℝ} (hf : ∀ x, (s x).Finite)
    (hs : SA K (fun p : X × ℝ => p.2 ∈ s p.1)) (n : ℕ) :
    SA K (fun x => tick (s x) n) := by
  induction n with
  | zero => exact SA.zero
  | succ n ih =>
    let t (x : X) := insert 1 (s x ∩ Ioi (tick (s x) n))
    refine SA.of_unique (p := fun x y => IsLeast (t x) y) ?_
      (fun x => tick_spec (hf x) n) (fun x y h => (tick_spec (hf x) n).unique h)
    simp only [IsLeast, mem_lowerBounds, t, mem_insert_iff, mem_inter_iff, mem_Ioi]
    sadef

/-- A family of fans partitioning the unit interval, up to finitely many
points on each fiber. Only nonzero slopes are used. -/
structure Fan {Y : Type*} (ι : Type*) (marks : Y → Set ℝ) where
  a : ι → Y → ℝ
  b : ι → Y → ℝ
  good (x i) : b i x ≠ 0 → ∀ t ∈ Ioo 0 2, a i x + b i x * t ∈ Ioo 0 1 \ marks x
  sep (x i j) : b i x ≠ 0 → b j x ≠ 0 → ∀ t ∈ Ioo 0 1, ∀ u ∈ Ioo 0 1,
    a i x + b i x * t = a j x + b j x * u → i = j
  cover (x) : ∀ z ∈ Ioo 0 1, ∃ i, b i x ≠ 0 ∧ ∃ t ∈ Icc 0 1, a i x + b i x * t = z

private def edge (l r : ℝ) (b : Bool) := cond b r l

private def speed (l r : ℝ) (b : Bool) := cond b ((l-r)/2) ((r-l)/2)

variable {l r t u : ℝ} {b : Bool}

private lemma speed_ne : speed l r b ≠ 0 ↔ l ≠ r := by
  cases b <;> simp [speed, sub_eq_zero, eq_comm (a := r) (b := l)]

private lemma inside (h : l < r) (ht : t ∈ Ioo 0 2) :
    edge l r b + speed l r b * t ∈ Ioo l r := by
  have lo := mul_pos (sub_pos.mpr h) ht.1
  have hi := mul_pos (sub_pos.mpr h) (sub_pos.mpr ht.2)
  cases b <;> simp [edge, speed] <;> constructor <;> linarith

private lemma beside {b'} (h : l < r) (ht : t < 1) (hu : u < 1)
    (he : edge l r b + speed l r b * t = edge l r b' + speed l r b' * u) : b = b' := by
  have ht' := mul_pos (sub_pos.mpr h) (sub_pos.mpr ht)
  have hu' := mul_pos (sub_pos.mpr h) (sub_pos.mpr hu)
  by_contra hn
  cases b <;> cases b' <;> try contradiction
  all_goals simp [edge, speed] at he; linarith

private lemma along {z} (hz : z ∈ Ioc l r) :
    ∃ b, ∃ t ∈ Icc 0 1, edge l r b + speed l r b * t = z := by
  obtain ⟨hl, hr⟩ := hz
  have h := sub_pos.mpr (hl.trans_le hr)
  rcases le_total (z-l) (r-z) with he|he
  · refine ⟨false, 2*(z-l)/(r-l), ⟨by positivity, (div_le_one h).mpr (by linarith)⟩, ?_⟩
    simp [edge, speed]; field_simp; ring
  · refine ⟨true, 2*(r-z)/(r-l), ⟨by positivity, (div_le_one h).mpr (by linarith)⟩, ?_⟩
    simp [edge, speed]; field_simp; ring

lemma exists_fan {s : X → Set ℝ} {d} (hf : ∀ x, (s x).Finite)
    (hd : ∀ x, (s x).ncard < d)
    (hs : SA K (fun p : X × ℝ => p.2 ∈ s p.1)) :
    ∃ F : Fan (Fin d × Bool) s, (∀ i, SA K (F.a i)) ∧ ∀ i, SA K (F.b i) := by
  have hsa := sa_tick hf hs
  let l (i : Fin d) (x : X) := tick (s x) i.val
  let r (i : Fin d) (x : X) := tick (s x) (i.val+1)
  have lt {i x b} (h : speed (l i x) (r i x) b ≠ 0) : l i x < r i x :=
    lt_of_le_of_ne (tick_mono (hf x) (Nat.le_succ _)) (speed_ne.mp h)
  refine ⟨⟨fun i x => edge (l i.1 x) (r i.1 x) i.2, fun i x => speed (l i.1 x) (r i.1 x) i.2,
    ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x i h t ht
    have hh := inside (b := i.2) (lt h) ht
    exact ⟨⟨(tick_nonneg (hf x) _).trans_lt hh.1, hh.2.trans_le (tick_le (hf x) _)⟩,
      tick_free (hf x) hh⟩
  · rintro x ⟨i, b⟩ ⟨j, c⟩ hi hj t ht u hu e
    dsimp only at hi hj e
    have hit := inside (b := b) (lt hi) ⟨ht.1, ht.2.trans one_lt_two⟩
    have hju := inside (b := c) (lt hj) ⟨hu.1, hu.2.trans one_lt_two⟩
    rw [e] at hit
    rcases lt_trichotomy i j with h|rfl|h
    · exact False.elim ((hju.1.trans hit.2).not_ge (tick_mono (hf x) h))
    · exact Prod.ext rfl (beside (lt hi) ht.2 hu.2 e)
    · exact False.elim ((hit.1.trans hju.2).not_ge (tick_mono (hf x) h))
  · intro x z hz
    obtain ⟨i, hi⟩ := tick_cross (hf x) (hd x) hz
    obtain ⟨b, hb⟩ := along hi
    exact ⟨(i, b), speed_ne.mpr (hi.1.trans_le hi.2).ne, hb⟩
  · rintro ⟨i, _|_⟩
    · exact hsa i.val
    · exact hsa (i.val+1)
  · rintro ⟨i, _|_⟩ <;> simp [speed, l, r] <;> exact ((hsa _).sub (hsa _)).div (by sadef)

end OAI.NumberTheory.Transcendence.Rect
