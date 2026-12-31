module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.LocalCore

/-!
Induction organizing the particle moves.

For `Travel` we first successively subdivide into sufficiently short depth steps
that don't straddle any root contact. Within such a step, induct on the number
of players still waiting this step and pick a heaviest. Reduces to `Roll`.
Peers wait in the same disc (and have identical contact rows). All other
players are farther away or already moved, contact ≤ the finish depth.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {I : Type} [Fintype I] [Nonempty I]

variable {R : Campaign p K I} {b : Board K I} {j : ℕ} {l t : ℝ} {i k : I}

/-- One winner, ready to move. -/
structure Turn (R : Campaign p K I) (b : Board K I) (j : ℕ) (l t : ℝ) (i : I) : Prop
    extends Ready R b j l t where
  strict_lt : l < t
  rat_l : RatDepth l
  rat_t : RatDepth t
  short : 32 * ((t - l) * Fintype.card I) ≤ R.g
  gap : ∀ i k, l < R.P.pair i k → t ≤ R.P.pair i k
  live : i ∈ b.s
  waiting : b.d i i = t
  heavy : ∀ k ∈ b.wait t, b.m k ≤ b.m i

/-- Continuation hypothesis. -/
def Next (R : Campaign p K I) (b : Board K I) (j : ℕ) (l t w : ℝ) : Prop :=
  ∀ c, Ready R c j l t → c.wait t ⊂ b.wait t → R.Bound c j w

def Campaign.Roll (R : Campaign p K I) : Prop :=
  ∀ {b j l t i w}, Turn R b j l t i → Next R b j l t w → R.Bound b j w

variable {w : ℝ}

lemma Turn.reduce (a : Turn R b j l t i) {c : Board K I}
    (no : i ∉ c.wait t) (sub : c.wait t ⊆ b.wait t) : c.wait t ⊂ b.wait t :=
  ⟨sub, fun s => no (s (mem_filter.mpr ⟨a.live, a.waiting⟩))⟩

private lemma reduce_wait (roll : R.Roll) (hlt : l < t) (rl : RatDepth l) (rt : RatDepth t)
    (short : 32 * ((t - l) * Fintype.card I) ≤ R.g)
    (gap : ∀ i k, l < R.P.pair i k → t ≤ R.P.pair i k)
    (end_ : ∀ b, Ready R b j l l → R.Bound b j w)
    (n : ℕ) : ∀ b, Ready R b j l t → (b.wait t).card = n → R.Bound b j w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b ready hn
    by_cases hw : (b.wait t).Nonempty
    · obtain ⟨i, hi, heavy⟩ := exists_max_image (b.wait t) b.m hw
      obtain ⟨live, waiting⟩ := mem_filter.mp hi
      exact roll (i := i) ⟨ready, hlt, rl, rt, short, gap, live, waiting, heavy⟩
        (fun c r s => ih _ ((card_lt_card s).trans_eq hn) c r rfl)
    exact end_ b (ready.done hw)

namespace Subdivision

variable (P : ℝ → Prop) (A B : ℝ) (δ : ℝ)

private def LocalStep (s : Finset ℝ) : Prop :=
  ∀ x y, A ≤ x → y ≤ B → RatDepth x → RatDepth y → x < y → y - x ≤ δ →
    (∀ z ∈ s, x < z → y ≤ z) → P x → P y

private lemma remove (s : Finset ℝ) (rat : ∀ z ∈ s, RatDepth z)
    (step : LocalStep P A B δ s) : LocalStep P A B δ ∅ := by
  induction s using Finset.induction_on with
  | empty => exact step
  | @insert z s hz ih =>
    rw [forall_mem_insert] at rat
    apply ih rat.2
    intro x y hx hy rx ry lt d gap px
    by_cases h : x < z ∧ z < y
    · refine step z y (hx.trans h.1.le) hy rat.1 ry h.2
        ((sub_le_sub le_rfl h.1.le).trans d) ?_
        (step x z hx (h.2.le.trans hy) rx rat.1 h.1
          ((sub_le_sub h.2.le le_rfl).trans d) ?_ px)
      · rw [forall_mem_insert]
        exact ⟨fun f => (f.false).elim, fun a ha h' => gap a ha (h.1.trans h')⟩
      · rw [forall_mem_insert]
        exact ⟨fun _ => le_rfl, fun a ha h' => h.2.le.trans (gap a ha h')⟩
    refine step x y hx hy rx ry lt d ?_ px
    rw [forall_mem_insert]
    exact ⟨fun h' => le_of_not_gt fun g => h ⟨h', g⟩, gap⟩

private lemma across (s : Finset ℝ) (pos : 0 < δ) (rat : ∀ z ∈ s, RatDepth z)
    (step : LocalStep P A B δ s)
    (hl : A ≤ l) (lt : l ≤ t) (ht : t ≤ B) (rl : RatDepth l) (rt : RatDepth t)
    (pl : P l) : P t := by
  have go := remove P A B δ s rat step
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn pos
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - l) / q)
  rw [div_lt_iff₀ hq] at hn
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_neg] at hn
    exact (hn.not_ge lt).elim
  | succ n ih =>
    rcases lt.eq_or_lt with rfl | h
    · exact pl
    by_cases d : t - l ≤ δ
    · exact go l t hl ht rl rt h d (by simp) pl
    have hz : l ≤ t - q := by linarith only [d, hq']
    have zt := sub_lt_self t hq
    have rz := rt.sub (show RatDepth q from ⟨q, rfl⟩)
    exact go (t - q) t (hl.trans hz) ht rz rt zt (by rw [sub_sub_cancel]; exact hq'.le)
      (by simp) (ih hz (zt.le.trans ht) rz (by rw [Nat.cast_succ] at hn; linarith only [hn]))

end Subdivision

lemma travel_of_roll (roll : R.Roll) : R.Travel := by
  intro j _ base x y hx hxy hy rx ry
  let s := univ.image (Function.uncurry R.P.pair)
  have hpos : 0 < 32 * (Fintype.card I : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  refine Subdivision.across (fun z => ∀ b, Ready R b j z z → R.Bound b j base) _ _ _
    s (div_pos R.gpos hpos) ?_ ?_ hx hxy hy rx ry
  · intro z hz
    obtain ⟨⟨i, k⟩, _, rfl⟩ := mem_image.mp hz
    change RatDepth (R.P.pair i k)
    rcases eq_or_ne i k with rfl | h
    · rw [R.sound.pair_self]
      exact RatDepth.zero
    exact R.val.rat _ _ (R.sound.pair_depth i k h)
  intro u v hu _ ru rv huv d gap end_ b ready
  refine reduce_wait roll huv ru rv ?_ ?_ end_ _ b (ready.begin_step hu huv.le) rfl
  · rw [le_div_iff₀ hpos] at d
    rwa [mul_left_comm]
  exact fun i k => gap _ (mem_image.mpr ⟨(i, k), mem_univ _, rfl⟩)

/-- Players with which the candidate can merge. -/
def Board.peers {L J : Type} (b : Board L J) (i : J) (t : ℝ) :=
  b.s.filter fun k => k ≠ i ∧ b.d i k = t

omit [NontriviallyNormedField K] [IsUltrametricDist K] [Fintype I] [Nonempty I] in
lemma peer (hk : k ∈ b.peers i t) : k ∈ b.s ∧ k ≠ i ∧ b.d i k = t :=
  mem_filter.mp hk

namespace Turn

open ArithmeticGeometry.Langlands

variable (a : Turn R b j l t i)
include a

lemma at_peer (hk : k ∈ b.peers i t) : b.d k k = t := by
  obtain ⟨h, _, e⟩ := peer hk
  refine le_antisymm (a.upper h h) ?_
  rw [← e, a.symm a.live h]
  exact a.max h a.live

lemma lighter (hk : k ∈ b.peers i t) : b.m k ≤ b.m i :=
  a.heavy k (mem_filter.mpr ⟨(peer hk).1, a.at_peer hk⟩)

lemma sep_peer (hk : k ∈ b.peers i t) : Depth p (b.x i - b.x k) t :=
  (peer hk).2.2 ▸ a.sep a.live (peer hk).1 (peer hk).2.1.symm

lemma other (hk : k ∈ b.s) (hki : k ≠ i) (h : k ∉ b.peers i t) : b.d i k ≤ l := by
  have lt := (a.upper a.live hk).lt_of_ne (fun e => h (mem_filter.mpr ⟨hk, hki, e⟩))
  by_contra! high
  have sk : b.d k k = t := (a.self hk).resolve_left fun e =>
    high.not_ge (by rw [← e, a.symm a.live hk]; exact a.max hk a.live)
  have d : Deep p ((R.P.z i - R.P.z k) - (b.x i - b.x k)) t := by
    rw [sub_sub_sub_comm]
    exact ((a.near a.live).symm.mono a.waiting.ge).sub ((a.near hk).symm.mono sk.ge)
  have e := (R.sound.pair_depth i k hki.symm).unique
    ((a.sep a.live hk hki.symm).of_sub d lt)
  rw [← e] at high lt
  exact lt.not_ge (a.gap i k high)

lemma row (hk : k ∈ b.peers i t) {d : I} (hd : d ∈ b.s) : b.d k d = b.d i d := by
  obtain ⟨h, hki, e⟩ := peer hk
  rcases eq_or_ne i d with rfl | h1
  · rw [a.symm h hd, a.waiting, e]
  rcases eq_or_ne k d with rfl | h2
  · rw [a.at_peer hk, e]
  have near := (a.sep_peer hk).deep
  have sep := a.sep a.live hd h1
  have sep' := a.sep h hd h2
  exact le_antisymm
    (sep.deep_iff.mp ((near.mono (a.upper h hd)).trans sep'.deep))
    (sep'.deep_iff.mp ((near.symm.mono (a.upper a.live hd)).trans sep.deep))

lemma col (hk : k ∈ b.peers i t) {d : I} (hd : d ∈ b.s) : b.d d k = b.d d i := by
  rw [a.symm hd (peer hk).1, a.row hk hd, a.symm a.live hd]

lemma load_peer (hk : k ∈ b.peers i t) : b.load k = b.load i :=
  sum_congr rfl fun _ hd => by rw [a.row hk hd]

lemma load_rat : RatDepth (b.load i) := by
  refine RatDepth.sum fun k hk => RatDepth.mul ?_ (a.rational hk)
  rcases eq_or_ne i k with rfl | h
  · rw [a.waiting]
    exact a.rat_t
  exact R.val.rat _ _ (a.sep a.live hk h)

lemma domain (y : BLine K) (hy : y (b.x i) ≤ pRad p l) : y ∈ R.P.dom := by
  have near := (a.near a.live).mono (a.lower a.live)
  apply R.sound.in_dom i
  refine le_trans ?_ (pRad_le_pRad.mpr a.bottom)
  exact (y.le_max _ _).trans (max_le hy (by rw [dist_eq_norm]; exact near))

end Turn

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep
