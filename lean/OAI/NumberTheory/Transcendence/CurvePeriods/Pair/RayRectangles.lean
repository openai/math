module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.RayMixing

/-!
# Rectangles of factorizations along a ray

We take the *least* prime factor from each of the two bands (when available).
Writing n as b*q*r, group by a bin key for the two primes; for each b
the admissible primes q and r run over initial segments of the bins. We keep
the corresponding rectangle only when it falls entirely in the range of
summation, paying for discards near the endpoints.

Combining that partition with two-factor mixing we prove the desired
single-modulus averaging theorem `Law.estimate`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ray

open Finset Real Ultra
open scoped Classical

/-- Our interval condition allows also restricting which powers of 2
occur by exact divisibility. -/
def Interval (I : Finset ℕ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ b d e, Odd d → Odd e → b*d ∈ I → x ≤ b*e → b*e ≤ y → b*e ∈ I

namespace Rect

def low (N : ℝ) := KT.band N (1/16) (1/8)
def high (N : ℝ) := KT.band N (3/16) (1/4)

def bin (N : ℝ) (q : ℕ) := ⌊log N * log q⌋₊

abbrev Key := ℕ × ℕ

def keys (N : ℝ) : Finset Key := (low N).image (bin N) ×ˢ (high N).image (bin N)

def lot (N : ℝ) (s : Finset ℕ) (i : ℕ) := {q ∈ s | bin N q = i}

def divs (s : Finset ℕ) (n : ℕ) := {p ∈ s | p ∣ n}

def choices (N : ℝ) (s : Finset ℕ) (i b : ℕ) :=
  {q ∈ lot N s i | ∀ p ∈ divs s b, q ≤ p}

def qs (N : ℝ) (k : Key) := choices N (low N) k.1
def rs (N : ℝ) (k : Key) := choices N (high N) k.2

def maximum (I : Finset ℕ) := I.sup id

def parents (N : ℝ) (I : Finset ℕ) (k : Key) :=
  {b ∈ range (maximum I + 1) |
    (qs N k b).Nonempty ∧ (rs N k b).Nonempty ∧
    ∀ q ∈ qs N k b, ∀ r ∈ rs N k b, b * (q*r) ∈ I}

def weight (N : ℝ) (k : Key) (b : ℕ) : ℝ := #(qs N k b) * #(rs N k b)

def mass (N : ℝ) (I : Finset ℕ) (k : Key) := ∑ b ∈ parents N I k, weight N k b

abbrev Leaf := (_ : Key) × (_ : ℕ) × (ℕ × ℕ)

def leaves (N : ℝ) (I : Finset ℕ) : Finset Leaf :=
  (keys N).sigma fun k => (parents N I k).sigma fun b => qs N k b ×ˢ rs N k b

def num (t : Leaf) := t.2.1 * (t.2.2.1 * t.2.2.2)

def covered (N : ℝ) (I : Finset ℕ) := (leaves N I).image num

section

variable {N : ℝ} {I s : Finset ℕ} {k : Key} {q r b i : ℕ}

lemma weight_nn (N : ℝ) (k : Key) (b : ℕ) : 0 ≤ weight N k b := by unfold weight; positivity
lemma mass_nn (N : ℝ) (I : Finset ℕ) (k : Key) : 0 ≤ mass N I k :=
  sum_nonneg fun _ _ => weight_nn ..

lemma choice (h : q ∈ choices N s i b) :
    q ∈ s ∧ bin N q = i := mem_filter.mp (mem_filter.mp h).1

lemma choice_lot (N : ℝ) (s : Finset ℕ) (i b : ℕ) :
    choices N s i b ⊆ lot N s i := filter_subset ..

def initial (N : ℝ) (s : Finset ℕ) (i p : ℕ) := {q ∈ lot N s i | q ≤ p}

lemma initial_segment (h : (choices N s i b).Nonempty) :
    ∃ p ∈ lot N s i, choices N s i b = initial N s i p := by
  obtain ⟨ho,hp⟩ := mem_filter.mp ((choices N s i b).max'_mem h)
  refine ⟨_,ho, ?_⟩
  ext q
  rw [initial, mem_filter]
  constructor
  · exact fun hq => ⟨(mem_filter.mp hq).1, le_max' _ _ hq⟩
  · exact fun ⟨hq,e⟩ => mem_filter.mpr ⟨hq, fun _ ht => e.trans (hp _ ht)⟩

lemma full (h : b ∈ parents N I k) :
    (qs N k b).Nonempty ∧ (rs N k b).Nonempty ∧
    ∀ q ∈ qs N k b, ∀ r ∈ rs N k b, b * (q*r) ∈ I :=
  (mem_filter.mp h).2

lemma mem_leaf :
    (⟨k,b,q,r⟩ : Leaf) ∈ leaves N I ↔
      k ∈ keys N ∧ b ∈ parents N I k ∧ q ∈ qs N k b ∧ r ∈ rs N k b := by
  simp [leaves]

lemma covered_sub (N : ℝ) (I : Finset ℕ) : covered N I ⊆ I := by
  intro n hn
  obtain ⟨⟨k,b,q,r⟩, ht, rfl⟩ := mem_image.mp hn
  obtain ⟨_,hb,hq,hr⟩ := mem_leaf.mp ht
  exact (full hb).2.2 _ hq _ hr

lemma low_prime (hq : q ∈ low N) : q.Prime := (KT.mem_band.mp hq).1
lemma high_prime (hr : r ∈ high N) : r.Prime := (KT.mem_band.mp hr).1

structure Nice (N : ℝ) : Prop where
  size : 4 ≤ log N
  odd_low : ∀ q ∈ low N, Odd q
  odd_high : ∀ r ∈ high N, Odd r
  sep : ∀ q ∈ low N, ∀ r ∈ high N, q < r

private def First (s : Finset ℕ) (n q : ℕ) :=
  IsLeast ((divs s n : Finset ℕ) : Set ℕ) q

private lemma first_of_choice (hp : ∀ p ∈ s, Nat.Prime p)
    (hr : r.Prime) (hne : ∀ p ∈ s, p ≠ r)
    (hq : q ∈ choices N s i b) : First s (b * (q*r)) q := by
  have hm := (choice hq).1
  refine ⟨mem_filter.mpr ⟨hm, dvd_mul_of_dvd_right (dvd_mul_right ..) _⟩, ?_⟩
  intro p hpm
  obtain ⟨hps,hd⟩ := mem_filter.mp hpm
  rcases (hp p hps).dvd_mul.mp hd with h|h
  · exact (mem_filter.mp hq).2 p (mem_filter.mpr ⟨hps,h⟩)
  rcases (hp p hps).dvd_mul.mp h with h|h
  · exact ((Nat.prime_dvd_prime_iff_eq (hp p hps) (hp q hm)).mp h).ge
  · exact (hne p hps ((Nat.prime_dvd_prime_iff_eq (hp p hps) hr).mp h)).elim

private lemma Nice.both (h : Nice N) (hq : q ∈ qs N k b) (hr : r ∈ rs N k b) :
    First (low N) (b * (q*r)) q ∧ First (high N) (b * (q*r)) r := by
  have hqm := (choice hq).1
  have hrm := (choice hr).1
  constructor
  · exact first_of_choice (fun _ => low_prime) (high_prime hrm)
      (fun _ hp => (h.sep _ hp _ hrm).ne) hq
  · rw [mul_comm q]
    exact first_of_choice (fun _ => high_prime) (low_prime hqm)
      (fun _ hp => (h.sep _ hqm _ hp).ne') hr

lemma Nice.inj (h : Nice N) (I : Finset ℕ) : Set.InjOn num (leaves N I) := by
  rintro ⟨k,b,q,r⟩ ht ⟨k',b',q',r'⟩ ht' e
  obtain ⟨_,_,hq,hr⟩ := mem_leaf.mp ht
  obtain ⟨_,_,hq',hr'⟩ := mem_leaf.mp ht'
  change b * (q*r) = b' * (q'*r') at e
  have h₁ := h.both hq hr
  rw [e] at h₁
  obtain ⟨h₂,h₃⟩ := h.both hq' hr'
  obtain rfl : q = q' := h₁.1.unique h₂
  obtain rfl : r = r' := h₁.2.unique h₃
  obtain rfl : k = k' := Prod.ext
    ((choice hq).2.symm.trans (choice hq').2)
    ((choice hr).2.symm.trans (choice hr').2)
  obtain rfl : b = b' := mul_right_cancel₀
    (mul_ne_zero (low_prime (choice hq).1).ne_zero (high_prime (choice hr).1).ne_zero) e
  rfl

lemma Nice.sum (h : Nice N) (I : Finset ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ covered N I, f n =
      ∑ k ∈ keys N, ∑ b ∈ parents N I k,
        ∑ q ∈ qs N k b, ∑ r ∈ rs N k b, f (b * (q*r)) := by
  rw [covered, sum_image (h.inj I)]
  simp only [leaves, sum_sigma, sum_product, num]

lemma Nice.sum_mass (h : Nice N) (I : Finset ℕ) :
    ∑ k ∈ keys N, mass N I k ≤ (#I : ℝ) := by
  have eq := h.sum I (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at eq
  simp only [mass, weight, ← eq]
  exact Nat.cast_le.mpr (card_le_card (covered_sub ..))

lemma Nice.bin_log (h : Nice N) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (e : bin N m = bin N n) :
    |log N * (log m - log n)| ≤ 1 := by
  have hf (a : ℕ) (ha : 0 < a) : bin N a ≤ log N * log a ∧ log N * log a < bin N a + 1 :=
    ⟨Nat.floor_le (mul_nonneg (by linarith [h.size])
      (log_nonneg (by exact_mod_cast ha))), Nat.lt_floor_add_one _⟩
  have h₀ := hf m hm
  rw [e] at h₀
  rw [abs_le]
  constructor <;> linarith [hf n hn]

private lemma Nice.shift (h : Nice N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (e : |log N * (log y - log x)| ≤ 2) :
    |y-x| ≤ 4*x / log N := by
  have hp : 0 < log N := by linarith [h.size]
  have key {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (le : log N * (log y - log x) ≤ 2) :
      (y - x)*log N ≤ 2*y := by
    have hxy := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ hy] at hxy
    linarith only [mul_le_mul_of_nonneg_left hxy hp.le, mul_le_mul_of_nonneg_right le hy.le]
  rw [abs_le] at e ⊢
  constructor
  · have := key hy hx (by linarith)
    rw [neg_le, neg_sub, le_div_iff₀ hp]
    linarith
  · have := key hx hy e.2
    rw [le_div_iff₀ hp]
    rcases le_total y x with he|he
    · linarith
    · linarith [mul_le_mul_of_nonneg_left h.size (sub_nonneg.mpr he)]

lemma Nice.bin_le (h : Nice N) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (e : bin N m = bin N n) :
    (m : ℝ) ≤ 2 * n := by
  have le := h.shift (by positivity) (by positivity) ((h.bin_log hm hn e).trans (by norm_num))
  have : 4*(n:ℝ)/log N ≤ n := by
    rw [div_le_iff₀ (by linarith [h.size])]
    rw [mul_comm]; gcongr; exact h.size
  linarith [(abs_le.mp le).2]

def pad (N : ℝ) (I : Finset ℕ) := ⌈4 * maximum I / log N⌉₊

def Interior (N : ℝ) (I : Finset ℕ) (n : ℕ) : Prop :=
  ∃ x ∈ I, ∃ y ∈ I, x + pad N I ≤ n ∧ n + pad N I ≤ y

lemma le_maximum (hq : q ∈ I) : q ≤ maximum I := le_sup (f := id) hq

private lemma Nice.also (h : Nice N) (hI : Interval I) (hb : 0 < b)
    {q' r' : ℕ} (hq : q ∈ qs N k b) (hq' : q' ∈ qs N k b)
    (hr : r ∈ rs N k b) (hr' : r' ∈ rs N k b)
    (hm : b * (q*r) ∈ I) (hi : Interior N I (b * (q*r))) :
    b * (q'*r') ∈ I := by
  have qp := (low_prime (choice hq).1).pos
  have qp' := (low_prime (choice hq').1).pos
  have rp := (high_prime (choice hr).1).pos
  have rp' := (high_prime (choice hr').1).pos
  let n := b * (q*r)
  let n' := b * (q'*r')
  have hs : |log N * (log n' - log n)| ≤ 2 := by
    simp only [n, n', Nat.cast_mul]
    rw [log_mul, log_mul, log_mul, log_mul] <;> try positivity
    have h₁ := h.bin_log qp qp' ((choice hq).2.trans (choice hq').2.symm)
    have h₂ := h.bin_log rp rp' ((choice hr).2.trans (choice hr').2.symm)
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  have hlog : 0 ≤ log N := by linarith [h.size]
  have bd : |(n':ℝ) - n| ≤ pad N I :=
    (h.shift (by positivity) (by positivity) hs).trans <|
      le_trans (by gcongr; exact le_maximum hm) (Nat.le_ceil _)
  obtain ⟨x,hx,y,hy,hx',hy'⟩ := hi
  refine hI x hx y hy b (q*r) (q'*r')
    ((h.odd_low _ (choice hq).1).mul (h.odd_high _ (choice hr).1))
    ((h.odd_low _ (choice hq').1).mul (h.odd_high _ (choice hr').1)) hm ?_ ?_
  · have hx'' : x + (pad N I:ℝ) ≤ n := by exact_mod_cast hx'
    exact_mod_cast show (x:ℝ) ≤ n' by linarith [(abs_le.mp bd).1]
  · have hy'' : n + (pad N I:ℝ) ≤ y := by exact_mod_cast hy'
    exact_mod_cast show (n':ℝ) ≤ y by linarith [(abs_le.mp bd).2]

private lemma first_factor {n : ℕ} (hn : KT.hit s n ≠ ∅) :
    ∃ q ∈ s, q ∣ n ∧ ∀ b, b ∣ n → q ∈ choices N s (bin N q) b := by
  have ne : (divs s n).Nonempty := by
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
    obtain ⟨hs,hp⟩ := mem_inter.mp hp
    exact ⟨p, mem_filter.mpr ⟨hs,(Nat.mem_primeFactors.mp hp).2.1⟩⟩
  obtain ⟨hq,hd⟩ := mem_filter.mp ((divs s n).min'_mem ne)
  refine ⟨_,hq,hd, fun b hb => mem_filter.mpr ⟨mem_filter.mpr ⟨hq,rfl⟩, ?_⟩⟩
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  exact min'_le (divs s n) _ (mem_filter.mpr ⟨hp,hd.trans hb⟩)

lemma Nice.cover (h : Nice N) (hI : Interval I) {n : ℕ} (hp : 0 < n) (hn : n ∈ I)
    (hi : Interior N I n) (hl : KT.hit (low N) n ≠ ∅) (hh : KT.hit (high N) n ≠ ∅) :
    n ∈ covered N I := by
  obtain ⟨q,hq,qd,qh⟩ := first_factor (N := N) hl
  obtain ⟨r,hr,rd,rh⟩ := first_factor (N := N) hh
  have hc := (Nat.coprime_primes (low_prime hq) (high_prime hr)).mpr (h.sep _ hq _ hr).ne
  obtain ⟨b,e⟩ := hc.mul_dvd_of_dvd_of_dvd qd rd
  rw [mul_comm _ b] at e
  subst n
  let k := (bin N q, bin N r)
  have bd : b ∣ b * (q*r) := dvd_mul_right ..
  have hq' : q ∈ qs N k b := qh b bd
  have hr' : r ∈ rs N k b := rh b bd
  refine mem_image.mpr ⟨⟨k,b,q,r⟩, mem_leaf.mpr
    ⟨mem_product.mpr ⟨mem_image_of_mem _ hq, mem_image_of_mem _ hr⟩, ?_, hq', hr'⟩, rfl⟩
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hp bd).trans
    (le_maximum hn))), ⟨_,hq'⟩, ⟨_,hr'⟩, ?_⟩
  intro _ qu _ ru
  exact h.also hI (Nat.pos_of_dvd_of_pos bd hp) hq' qu hr' ru hn hi

def miss (I : Finset ℕ) (s : Finset ℕ) :=
  {n ∈ KT.upto (maximum I) | KT.hit s n = ∅}

lemma Nice.missing (h : Nice N) (hI : Interval I) (hne : I.Nonempty)
    (hp : ∀ n ∈ I, 0 < n) :
    #(I \ covered N I) ≤ (pad N I + (pad N I + 1)) +
      (#(miss I (low N)) + #(miss I (high N))) := by
  let x := I.min' hne
  let y := I.max' hne
  let d := pad N I
  have sub : I \ covered N I ⊆ (Ico x (x+d) ∪ Icc (y-d) y) ∪
      (miss I (low N) ∪ miss I (high N)) := by
    intro n hn
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hn
    simp only [mem_union, mem_Ico, mem_Icc]
    by_cases hx : x + d ≤ n
    case neg => exact .inl (.inl ⟨min'_le _ _ hm, by omega⟩)
    by_cases hy : n + d ≤ y
    case neg => exact .inl (.inr ⟨by omega, le_max' _ _ hm⟩)
    have hint : Interior N I n := ⟨_, min'_mem .., _, max'_mem .., hx, hy⟩
    have hu := KT.mem_upto.mpr ⟨(hp n hm).ne', Nat.cast_le.mpr (le_maximum hm)⟩
    right
    simp only [miss, mem_filter, hu, true_and]
    by_contra! e
    exact hn (h.cover hI (hp n hm) hm hint e.1.ne_empty e.2.ne_empty)
  refine (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans ?_) (card_union_le ..)))
  rw [Nat.card_Ico, Nat.card_Icc]
  omega

end

variable {N : Fam ℝ} {q r : Fam ℕ}

lemma low_bounds (hq : Ev (q ∈ low N)) :
    Ev (KT.stretch N (1/16) < q ∧ q ≤ KT.stretch N (1/8)) :=
  hq.mono fun _ hi => (KT.mem_band.mp hi).2

lemma high_bounds (hr : Ev (r ∈ high N)) :
    Ev (KT.stretch N (3/16) < r ∧ r ≤ KT.stretch N (1/4)) :=
  hr.mono fun _ hi => (KT.mem_band.mp hi).2

lemma low_gap (h : Large N) (hq : Ev (q ∈ low N)) : Gap (log N) ↑q := by
  scale_lp [low_bounds hq, KT.log_gap_stretch h (by norm_num : (0:ℝ)<1/16)]

lemma high_gap (h : Large N) (hr : Ev (r ∈ high N)) :
    Gap (log N) ↑r ∧ Gap ↑r N := by
  have g := (KT.stretch_gap_cutoff (a := 1/4) h (by norm_num) (by norm_num)).trans (KT.cutoff_gap h)
  scale_lp [g, high_bounds hr, KT.log_gap_stretch h (by norm_num : (0:ℝ)<3/16)]

lemma middle_gap (h : Large N) (hq : Ev (q ∈ low N)) (hr : Ev (r ∈ high N)) :
    Gap ↑q ↑r := by
  scale_lp [low_gap h hq, low_bounds hq, high_bounds hr,
    KT.stretch_gap h (by norm_num) (by norm_num : (1/8:ℝ)<3/16)]

lemma high_log (h : Large N) (hr : Ev (r ∈ high N)) :
    log r ≪[subpower (log N)] log N ^ (1/4:ℝ) := by
  scale_lp [high_gap h hr, high_bounds hr, always (KT.log_stretch N (1/4))]

lemma nice (h : Large N) : Ev (Nice N) := by
  have hl : Ev (∀ q ∈ low N, 2 < q) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hq => by scale_lp [low_gap h hq]
  have hh : Ev (∀ r ∈ high N, 2 < r) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hr => by scale_lp [high_gap h hr]
  have sep : Ev (∀ q ∈ low N, ∀ r ∈ high N, q < r) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hq => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hr => by scale_lp [middle_gap h hq hr]
  filter_upwards [h.log.ge 4, hl, hh, sep] with _ hN hl hh hs
  exact ⟨hN,
    fun q hq => (low_prime hq).odd_of_ne_two (hl q hq).ne',
    fun r hr => (high_prime hr).odd_of_ne_two (hh r hr).ne', hs⟩

-- Bin counts.
private lemma lot_count (h : Large N) (s : Fam (Finset ℕ))
    (hs : ∀ q : Fam ℕ, Ev (q ∈ s) → ↑q ≍[power N] 1) :
    ↑(#(s.image (bin N))) ≪[power (log N)] 1 := by
  -- Pick largest bin
  by_cases he : Ev (s.image (bin N) = ∅)
  · exact price_zero (he.mono fun _ hi => by simp [hi])
  have pick : Ev (∃ q ∈ s, #(s.image (bin N)) ≤ bin N q + 1) := by
    filter_upwards [ev_not.mpr he] with _ hi
    let t := s.image (bin N)
    have hn := nonempty_iff_ne_empty.mpr hi
    obtain ⟨q,hq,e⟩ := mem_image.mp (t.max'_mem hn)
    refine ⟨q,hq, ?_⟩
    rw [e]
    have sub : t ⊆ range (t.max' hn + 1) :=
      fun _ hm => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hm))
    simpa using card_le_card sub
  obtain ⟨q,hq⟩ := ev_exists.mp pick
  rw [ev_and] at hq
  scale_lp [log_price h (hs q hq.1), h.log, hq.2] unfold [bin]

lemma key_count (h : Large N) :
    ↑(#(keys N)) ≪[power (log N)] 1 := by
  simp only [keys, card_product, Nat.cast_mul]
  apply Price.mul_bound (lot_count h _ ?_) (lot_count h _ ?_)
  · intro q hq
    have g := (KT.stretch_gap_cutoff (a := 1/8) h (by norm_num) (by norm_num)).trans (KT.cutoff_gap h)
    scale_lp [g, low_gap h hq, low_bounds hq]
  · intro r hr
    scale_lp [high_gap h hr]

lemma bin_comparable (h : Large N) (hq : Ev (0 < q)) (hr : Ev (0 < r))
    (he : Ev (bin N q = bin N r)) : ↑q ≍[base] ↑r := by
  have e : Ev (q ≤ (2:ℝ)*r ∧ r ≤ (2:ℝ)*q) := by
    filter_upwards [nice h,hq,hr,he] with _ hn hi hj e
    exact ⟨hn.bin_le hi hj e, hn.bin_le hj hi e.symm⟩
  scale_lp [e]

lemma missing_count (h : Large N) {I : Fam (Finset ℕ)}
    (hs : Sized (subpower (log N)) I N) (hint : Ev (Interval I)) :
    ↑(#(I \ covered N I)) ≪[subpower (log N)] N / log N ^ (1/16:ℝ) := by
  by_cases he : Ev (I = ∅)
  · exact price_zero (he.mono fun _ hi => by simp [hi])
  have hn : Ev I.Nonempty := (ev_not.mpr he).mono fun _ => nonempty_iff_ne_empty.mpr
  have hx := hs.size (maximum I) (hn.mono fun _ hi => by
    simpa [maximum] using sup_mem_of_nonempty (f := id) hi)
  have lev : KT.Level N (KT.upto (maximum I)) id := by
    apply KT.level_upto h <;> scale_lp [hx, h]
  have l := lev.avoid (by norm_num) (by norm_num : (1/16:ℝ)<1/8) (by norm_num)
  have u := lev.avoid (by norm_num) (by norm_num : (3/16:ℝ)<1/4) (by norm_num)
  simp only [KT.card_upto, Nat.floor_natCast, id_eq] at l u
  have hp : ↑(pad N I) ≪[subpower (log N)] N / log N ^ (1/16:ℝ) := by
    scale_lp [hx, h] unfold [pad]
  have le : Ev (#(I \ covered N I) ≤ (pad N I + (pad N I + 1)) +
      (#(miss I (low N)) + #(miss I (high N)))) := by
    filter_upwards [nice h, hint, hn, hs.all_pos] with _ h' hi hj hk
    exact h'.missing hi hj hk
  scale_lp [l, u, hp, le, hx, h] unfold [low, high, miss]

/-! ### Bin pairs -/

structure Cell (N Q R : Fam ℝ) (I : Fam (Finset ℕ)) (k : Fam Key) : Prop
    extends Scales N Q R where
  sized : Sized (subpower (log N)) I N
  qlot : Sized base (lot N (low N) k.1) Q
  rlot : Sized base (lot N (high N) k.2) R

variable {Q R : Fam ℝ} {I : Fam (Finset ℕ)} {k : Fam Key}

lemma cell (h : Large N) (hs : Sized (subpower (log N)) I N)
    (hk : Ev (k ∈ keys N)) :
    ∃ Q R : Fam ℝ, Cell N Q R I k := by
  simp only [keys, mem_product, mem_image, ev_and, ev_exists] at hk
  obtain ⟨⟨q, hq, qe⟩,⟨r, hr, re⟩⟩ := hk
  have qp : Ev (0 < q) := hq.mono fun _ hi => (low_prime hi).pos
  have rp : Ev (0 < r) := hr.mono fun _ hi => (high_prime hi).pos
  refine ⟨↑q, ↑r, ⟨⟨low_gap h hq, middle_gap h hq hr, (high_gap h hr).2⟩, high_log h hr⟩, hs,
    ⟨by scale_lp [qp], ?_⟩, ⟨by scale_lp [rp], ?_⟩⟩
  · intro p hp
    simp only [lot, mem_filter, ev_and] at hp
    apply bin_comparable h (hp.1.mono fun _ hi => (low_prime hi).pos) qp
    exact (hp.2.and qe).mono fun _ hi => hi.1.trans hi.2.symm
  · intro p hp
    simp only [lot, mem_filter, ev_and] at hp
    exact bin_comparable h (hp.1.mono fun _ hi => (high_prime hi).pos) rp
      ((hp.2.and re).mono fun _ hi => hi.1.trans hi.2.symm)

variable {b : Fam ℕ}

lemma ev_full (hb : Ev (b ∈ parents N I k)) (hq : Ev (q ∈ qs N k b)) (hr : Ev (r ∈ rs N k b)) :
    Ev (b * (q*r) ∈ I) := by
  filter_upwards [hb,hq,hr] with _ hi hj hk
  exact (full hi).2.2 _ hj _ hk

namespace Cell

variable (h : Cell N Q R I k)
include h

lemma qs_size (b : Fam ℕ) : Sized base (qs N k b) Q :=
  h.qlot.subset (always (fun [Step] => choice_lot ..))

lemma rs_size (b : Fam ℕ) : Sized base (rs N k b) R :=
  h.rlot.subset (always (fun [Step] => choice_lot ..))

lemma weight_size (b : Fam ℕ) : weight N k b ≪[base] Q * R :=
  (h.qs_size b).card.mul (h.rs_size b).card

lemma parents_size :
    Sized (subpower (log N)) (parents N I k) (N/(Q*R)) := by
  refine ⟨by price [h.gaps], ?_⟩
  intro b hb
  obtain ⟨q,hq⟩ := ev_exists.mp (show Ev (∃ q, q ∈ qs N k b) from
    hb.mono fun _ hi => (full hi).1)
  obtain ⟨r,hr⟩ := ev_exists.mp (show Ev (∃ r, r ∈ rs N k b) from
    hb.mono fun _ hi => (full hi).2.1)
  have sz := h.sized.size _ (ev_full hb hq hr)
  simp only [Nat.cast_mul] at sz
  price [sz, (h.qs_size b).size q hq, (h.rs_size b).size r hr, h.gaps]

lemma uniform {t : Fam (Finset ℕ)} (sub : Ev (t ⊆ parents N I k))
    (hn : N ≪[subpower N] ↑(#t)) :
    ∃ u : Fam (Finset ℕ), Ev (u ⊆ t) ∧ N ≪[subpower N] ↑(#u) ∧
      ∃ b₀ : Fam ℕ, Ev (b₀ ∈ u) ∧
        Ev (∀ b ∈ u, qs N k b = qs N k b₀ ∧ rs N k b = rs N k b₀) := by
  obtain ⟨u,hu,hm,same⟩ := thin (s := t) (C := subpower N)
    (ev_nonempty (by scale_lp [h.gaps, hn]))
    (lot N (low N) k.1 ×ˢ lot N (high N) k.2)
    (fun b p => qs N k b = initial N (low N) k.1 p.1 ∧ rs N k b = initial N (high N) k.2 p.2)
    (by
      simp only [card_product, Nat.cast_mul]
      price [h.qlot.card, h.rlot.card, h.gaps])
    (by
      filter_upwards [sub] with _ hs b hb
      obtain ⟨q,hq,eq⟩ := initial_segment (full (hs hb)).1
      obtain ⟨r,hr,er⟩ := initial_segment (full (hs hb)).2.1
      exact ⟨(q,r), mem_product.mpr ⟨hq,hr⟩, eq, er⟩)
  obtain ⟨b₀,h₀⟩ := ev_exists.mp (show Ev (∃ b₀, b₀ ∈ u) from
    ev_nonempty (by scale_lp [h.gaps, hn, hm]))
  refine ⟨u,hu,hn.trans hm,b₀,h₀,?_⟩
  filter_upwards [same,h₀] with _ hi hj b hb
  obtain ⟨_,_,hee⟩ := hi
  exact ⟨(hee b hb).1.trans (hee _ hj).1.symm, (hee b hb).2.trans (hee _ hj).2.symm⟩

lemma many (b : Fam ℕ) (hw : Q * R ≪[power (log N)] weight N k b) :
    Many N Q (qs N k b) ∧ Many N R (rs N k b) := by
  refine ⟨⟨(h.qs_size b).mono (base_le _), ?_, fun _ hq =>
      hq.mono fun _ hi => low_prime (choice hi).1⟩,
    ⟨(h.rs_size b).mono (base_le _), ?_, fun _ hr =>
      hr.mono fun _ hi => high_prime (choice hi).1⟩⟩
  · price [(h.rs_size b).card, hw, h.gaps] unfold [weight]
  · price [(h.qs_size b).card, hw, h.gaps] unfold [weight]

end Cell

/-! ## Accounting -/

/-- Budget for a key. -/
def fund (N : ℝ) (I : Finset ℕ) (k : Key) :=
  mass N I k + N / (#(keys N)+1)

lemma mass_price (h : Large N) (k : Fam Key) (I : Fam (Finset ℕ)) :
    mass N I k ≪[base] fund N I k := by
  exact Price.of_le (always (mass_nn ..)) <| (h.ge 0).mono fun _ hi =>
    le_add_of_nonneg_right (by positivity)

lemma fund_pos {N : ℝ} (h : 0 < N) (I : Finset ℕ) (k : Key) :
    0 < fund N I k :=
  add_pos_of_nonneg_of_pos (mass_nn ..) (by positivity)

lemma price_fund (h : Large N) (I : Fam (Finset ℕ)) (k : Fam Key) :
    N ≪[power (log N)] fund N I k := by
  have lb := always (le_add_of_nonneg_left (mass_nn N I k) (a := N/(#(keys N)+1)))
  scale_lp [lb, h, key_count h] unfold [fund]

lemma total_fund (h : Large N) (hs : Sized (subpower (log N)) I N) :
    ∑ k ∈ keys N, fund N I k ≪[subpower (log N)] N := by
  simp only [fund, sum_add_distrib, sum_const, nsmul_eq_mul]
  refine Price.add ((Price.of_le (always (sum_nonneg (fun _ _ => mass_nn ..)))
    ((nice h).mono fun _ hi => hi.sum_mass I)).trans hs.card) ?_
  scale_lp [always (le_add_of_nonneg_right zero_le_one (a := (#(keys N):ℝ)))]

open Arith Lat

variable {ι : Type} [Fintype ι] {A : Fam (Stem ι)} {B : Fam (Box ι)}

lemma error_bound (h : Law N A.L A.k) (hB : Box.Moderate (subpower (log N)) B)
    {n : Fam ℕ} (hn : ↑n ≍[subpower (log N)] N) :
    A.error B (cap N) n ≪[subpower (log N)] cap N := by
  scale_lp [hn, h.density, hB.vol, always ((A.node n).count_nn B),
    h.large, cap_specs h.large] unfold [Stem.error, Stem.forecast]

def value (N : ℝ) (A : Stem ι) (B : Box ι) (k : Key) (b : ℕ) :=
  A.block B (cap N) b (qs N k b) (rs N k b)

def charge (Q R : ℝ) (A : Stem ι) (b : ℕ) :=
  Q*R + short (A.node b) R

namespace Cell

variable (c : Cell N Q R I k) (h : Law N A.L A.k)
include c h

lemma value_bound (hB : Box.Moderate (subpower (log N)) B)
    (hb : Ev (b ∈ parents N I k)) :
    value N A B k b ≪[power (log N)] 1 := by
  unfold value Stem.block
  exact price_expect_const fun q hq => price_expect_const fun r hr =>
    ((error_bound h hB (c.sized.size _ (ev_full hb hq hr))).mono
      (subpower_le_power _)).trans (cap_specs h.large).2.2

variable [Nontrivial ι] [GonLaws.{0}]

lemma total_charge :
    ∑ b ∈ parents N I k, charge Q R A b ≪[power (log N)] fund N I k := by
  simp only [charge, sum_add_distrib, sum_const, nsmul_eq_mul]
  apply Price.trans _ (price_fund h.large _ _)
  have sh : ∑ b ∈ parents N I k, short (A.node b) R ≪[subpower (log N)] N :=
    h.sum_short c.gaps.2.2.left (by price [c.gaps]) c.parents_size
  price [sh, c.parents_size.card, c.gaps]

lemma good (hb : Ev (b ∈ parents N I k))
    (cheap : charge Q R A b ≪[power (log N)] weight N k b) :
    (Many N Q (qs N k b) ∧ Many N R (rs N k b)) ∧
    (A.node b).mesh ≪≪[subpower R] 1 := by
  have rp := c.gaps.2.2.left.gt 0
  have bd : Ev (Q*R ≤ charge Q R A b ∧ short (A.node b) R ≤ charge Q R A b) := by
    filter_upwards [rp, c.gaps.1.right.ge 0] with _ rp qp
    exact ⟨le_add_of_nonneg_right (short_nn _ rp.le), le_add_of_nonneg_left (by positivity)⟩
  refine ⟨c.many b (by scale_lp [bd, cheap, c.gaps]), ?_⟩
  apply Price.trans_saving (mesh_of_pressure _ (radius_pos ι rp) ?_)
    (radius_small ι rp (by price [c.gaps]))
  have nn : Ev (0 ≤ short (A.node b) R) := rp.mono fun _ hp => short_nn _ hp.le
  scale_lp [pressure_short (A.node b) rp, nn, bd, cheap, c.weight_size b, c.gaps,
    h.dens (c.parents_size.positive hb), c.parents_size.size b hb] unfold [Stem.node]

lemma estimate (hB : Box.Moderate (subpower (log N)) B) :
    ∑ b ∈ parents N I k, weight N k b * value N A B k b
      ≪≪[subpower (log N)] fund N I k := by
  refine saving_groups (power (log N)) (Q*R) (charge Q R A)
    (subpower_le_power _) ((h.large.gt 0).mono (fun _ hp => fund_pos hp I k))
    ?_ (fun b hb => ⟨(c.weight_size b).of_base, c.value_bound h hB hb⟩)
    (mass_price h.large k I).of_base (c.total_charge h) ?_
  · filter_upwards [c.gaps.1.right.ge 0, c.gaps.2.2.left.ge 0] with _ qp rp
    exact fun _ _ => ⟨weight_nn .., add_nonneg (mul_nonneg qp rp) (short_nn _ rp)⟩
  intro t ht hm cheap
  have hn : N ≪[subpower N] ↑(#t) := by
    price [hm, c.gaps, price_fund h.large I k]
  obtain ⟨s,hs,hm',b₀,h₀,same⟩ := c.uniform ht hn
  have sub : Ev (s ⊆ parents N I k) :=
    (hs.and ht).mono fun _ hi => hi.1.trans hi.2
  have ok (b : Fam ℕ) (hb : Ev (b ∈ s)) :=
    c.good h ((sub.and hb).mono fun _ hi => hi.1 hi.2)
      (cheap b ((hs.and hb).mono fun _ hi => hi.1 hi.2))
  have panel : Panel N Q R A s (qs N k b₀) (rs N k b₀) :=
    ⟨c.toScales, h, (ok b₀ h₀).1.1, (ok b₀ h₀).1.2, c.parents_size.subset sub, hm',
      fun b hb => (ok b hb).2⟩
  obtain ⟨u,hu,ne,save⟩ := panel.select hB
  refine ⟨u, (hu.and hs).mono (fun _ hi => hi.1.trans hi.2), ne, save.congr_left ?_⟩
  filter_upwards [same,hu] with _ he hi
  refine expect_congr rfl fun b hb => ?_
  rw [value, (he b (hi hb)).1, (he b (hi hb)).2]

end Cell

lemma Nice.account {N : ℝ} (hn : Nice N) (A : Stem ι) (B : Box ι) (I : Finset ℕ) :
    ∑ n ∈ covered N I, A.error B (cap N) n =
      ∑ k ∈ keys N, ∑ b ∈ parents N I k, weight N k b * value N A B k b := by
  rw [hn.sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [weight, value, Stem.block, mul_comm (↑(#(qs ..)) : ℝ), mul_assoc,
      card_mul_expect, mul_sum]
  simp only [card_mul_expect]

variable [Nontrivial ι] [GonLaws.{0}]

lemma total_error (h : Law N A.L A.k) (hB : Box.Moderate (subpower (log N)) B)
    (hs : Sized (subpower (log N)) I N) (hint : Ev (Interval I)) :
    ∑ n ∈ I, A.error B (cap N) n ≪≪[subpower (log N)] N := by
  have core : ∑ n ∈ covered N I, A.error B (cap N) n ≪≪[subpower (log N)] N := by
    refine Price.trans_saving (.of_eq ((nice h.large).mono fun _ hi => hi.account A B I)) ?_
    refine saving_sum (fund N I)
      ((h.large.gt 0).mono (fun _ hp _ _ => (fund_pos hp _ _).le))
      (by price [h.large]) (total_fund h.large hs) ?_
    intro k hk _
    obtain ⟨Q,R,c⟩ := cell h.large hs hk
    exact c.estimate h hB
  have tail : ∑ n ∈ I \ covered N I, A.error B (cap N) n ≪≪[subpower (log N)] N := by
    apply Price.trans_saving (price_sum_const fun n hn =>
      error_bound h hB (hs.size n (hn.mono fun _ hi => (mem_sdiff.mp hi).1)))
    price [missing_count h.large hs hint, h.large.gap_log] unfold [cap]
  exact (tail.add core).congr_left (always (sum_sdiff (covered_sub ..)))

end Rect

open Lat Arith

/-- Single-modulus averaging (ray) theorem. -/
theorem Law.estimate {ι : Type} [Fintype ι] [Nontrivial ι] [GonLaws.{0}]
    {N : Fam ℝ} {L : Fam (Lat ι)} {k : Fam (Row ι)} {B : Fam (Box ι)} {I : Fam (Finset ℕ)}
    (h : Law N L k) (hB : Box.Moderate (subpower (log N)) B)
    (hs : Sized (subpower (log N)) I N) (hint : Ev (Interval I)) :
    ∑ n ∈ I, ((L.sieve k n).count B - B.vol * (L.dens / n))
      ≪≪[subpower (log N)] N := by
  obtain ⟨hl,ht,hp⟩ := cap_specs h.large
  have trim := h.trim hB hl ht (hp.mono h.large.gap_log.le) hs
  have err := Rect.total_error (A := ⟨L,k⟩) h hB hs hint
  simpa only [Stem.error, Stem.forecast, Stem.node, ← sum_add_distrib, sub_add_sub_cancel]
    using trim.add err

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ray
