module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.BalanceOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Sending through layouts

A pointwise (up to negligible errors) comparison on all positive shots gives
a threshold on sending. Even an exceptional set of primes is affordable,
provided of small mass relative to macro-width.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse
open scoped BigOperators

variable [Scope] [Clock]

/-- Lower bound on a nonnegatively weighted sum. -/
lemma ink_le_weights
    {ι : ∀ [Tick], Type*} [∀ [Tick], Nonempty ι]
    {s : ∀ [Tick], Finset ι} {p f : ∀ [Tick], ι → ℝ}
    {t : ∀ [Tick], ℝ}
    (hp : Often (∀ i ∈ s, 0 ≤ p i)) (hm : Moderate base (glim (∑ i ∈ s, p i)))
    (ht : Moderate base (glim t))
    (h : ∀ i : ∀ [Tick], ι, Often (i ∈ s ∧ 0 < p i) → ink t ≤ ink (f i)) :
    ink (∑ i ∈ s, p i) * ink t ≤ ink (∑ i ∈ s, p i * f i) := by
  classical
  let d : ∀ [Tick], ι → ℝ := fun i => if i ∈ s ∧ 0 < p i then -f i else -t
  obtain ⟨C,hC,hC'⟩ := ink_uniform (f := d) (cap := -t) (by
    intro i
    by_cases hi : Often (i ∈ s ∧ 0 < p i)
    · have : glim (d i) = glim (-f i) := by pulse [hi] with h; exact ite_eq_left h
      rw [ink_congr this, ink_neg, ink_neg]
      exact neg_le_neg (h _ hi)
    · apply ink_le; pulse [often_not.mpr hi] with h; exact (ite_eq_right h).le)
  have h' : ink t ≤ ink (-C) := by rw [ink_neg] at *; simpa using neg_le_neg hC
  rw [← ink_mul hm ht]
  have hm' : 0 ≤ glim (∑ i ∈ s, p i) := by pulse [hp] with h; exact Finset.sum_nonneg h
  refine (ink_mul_le_left h' hm hm').trans (ink_le ?_)
  pulse [hp,hC'] with hp hC'
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rcases (hp i hi).eq_or_lt with h0 | h0
  · simp [← h0]
  · refine mul_le_mul_of_nonneg_left ?_ h0.le
    have : d i = -f i := ite_eq_left ⟨hi,h0⟩
    have hx := hC' i
    rw [this] at hx
    simpa using neg_le_neg hx

variable {L : ∀ [Tick], Mill} {s : ∀ [Tick], Side} {A : ∀ [Tick], Alphabet}
variable {b c : ∀ [Tick], Band} {P : ∀ [Tick], Finset Nat.Primes}

lemma Fast.weight (h : Fast L s s.flip b c P)
    (hw : Often L.Works) (hb : Bench L s b) (hc : Bench L s.flip c) :
    ink (∑ p ∈ P, weight L s b c p) = 1 := by
  rw [← ink_one,ink_eq]
  refine (credit.subpower.moderate.trans between.subpower.moderate).of_negligible
    ((h.err hb hc).mono (leO_of_abs_le ?_))
  pulse [h.kit hw hb hc] with k
  rw [← Finset.sum_attach]
  exact k.total.trans (le_abs_self _)

/-- Fires estimate rowwise; loss charged to bad-prime weight. -/
lemma pool_loss (hw : Often L.Works) (h : Fast L s s.flip b c P)
    (hb : Bench L s b) (hc : Bench L s.flip c)
    {x : ∀ [Tick], (L.slot s b).Flag A} {y : ∀ [Tick], (L.slot s.flip c).Flag A}
    {t t' : ∀ [Tick], ℝ} (ht : Moderate base (glim t)) {B : ∀ [Tick], Finset Nat.Primes}
    (test : ∀ p : ∀ [Tick], Nat.Primes, Often (p ∈ P) →
      Often (0 < (shot s p).area (b.shape L.D s) (c.shape L.D s.flip)) →
      (Often (p ∉ B) → ink t ≤ ink (hit (shot s p) x y)) ∧
      (Often (p ∈ B) → ink t' ≤ ink (hit (shot s p) x y))) :
    ink t ≤ ink (pool P x y + (∑ p ∈ B, weight L s b c p) * |t-t'|) := by
  classical
  let f : ∀ [Tick], Nat.Primes → ℝ := fun p =>
    hit (shot s p) x y + if p ∈ B then |t-t'| else 0
  have hf (p : ∀ [Tick], Nat.Primes) (hp : Often (p ∈ P ∧ 0 < weight L s b c p)) :
      ink t ≤ ink (f p) := by
    obtain ⟨h₁,h₂⟩ := test p (by pulse [hp] with e; exact e.1) (by
      pulse [hp,hb.good,hc.good] with e g g'
      simpa using (lt_div_iff₀ (mul_pos g.mp g'.mp)).mp e.2)
    by_cases hm : Often (p ∈ B)
    · have : glim (f p) = glim (hit (shot s p) x y + |t-t'|) := by
        pulse [hm] with e; dsimp only [f]; rw [ite_eq_left e]
      rw [ink_congr this, ink_add, ink_abs, ink_sub]
      linarith [h₂ hm, le_abs_self (ink t-ink t')]
    · refine (h₁ (often_not.mpr hm)).trans (ink_le ?_)
      pulse [often_not.mpr hm] with e
      dsimp only [f]; rw [ite_eq_right e,add_zero]
  have we := h.weight hw hb hc
  have hq := ink_le_weights
    (by pulse [hb.good,hc.good] with g g'; exact fun p _ => weight_nonneg _ _ g g' p)
    (moderate_ink.mp (we ▸ moderate_one)) ht hf
  rw [we,one_mul] at hq
  refine hq.trans (ink_le ?_)
  pulse [hb.good,hc.good] with g g'
  simp only [f, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, ← Finset.sum_filter]
  apply add_le_add
  · rw [← Finset.sum_attach]; exact le_rfl
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => (Finset.mem_filter.mp hp).2
    exact fun p _ _ => mul_nonneg (weight_nonneg _ _ g g' _) (abs_nonneg _)

variable {v : ∀ [Tick], Band}

theorem Rare.expect (h : Rare b P) (hw : Often L.Works)
    (hb : Often b.Good) (hc : Often c.Good) (s : ∀ [Tick], Side) :
    Negligible base (glim (𝔼 i, ∑ p ∈ P, weight L s (b.cell i) c p)) := by
  change Negligible _ _ at h
  refine ((limited_std 2).moderate.mul_negligible h).mono (leO_of_abs_le ?_)
  pulse [hw,hb,hc] with k g g'
  rw [Finset.expect_sum_comm,abs_of_nonneg]
  · refine le_trans ?_ (le_abs_self _)
    simpa only [mul_div_assoc', Finset.mul_sum, Finset.sum_div] using
      Finset.sum_le_sum (s := P) fun p _ => expect_weight _ k s g g' p
  · exact Finset.sum_nonneg fun _ _ => Finset.expect_nonneg
      fun i _ => weight_nonneg _ _ (g.cell i) g' _

lemma Fires.expect {x : ∀ [Tick] (i : Row), (L.slot s (b.cell i)).Flag A}
    {y : ∀ [Tick], (L.slot s.flip v).Flag A} {t : ∀ [Tick], ℝ}
    (f : Fires b c x y t)
    (hw : Often L.Works) (h : Linked L s b c)
    (hb : Journey L s b) (hc : Often c.Good)
    (hv : Bench L s.flip v) (d : Often (v.Within c)) :
    ink t ≤ ink (𝔼 i, pool (zoneSet (Band.gap s b c)) (x i) y) := by
  obtain ⟨ht,B,t',r,ht',test⟩ := f
  have q := le_ink_avg
    (f := fun i => pool (zoneSet (Band.gap s b c)) (x i) y +
      (∑ p ∈ B, weight L s (b.cell i) v p) * |t-t'|) fun i => pool_loss hw (h.fastRow hb hc hv d i)
    (hb.row i) hv ht (fun p hp => test i p (by
      pulse [hp] with e; exact (mem_zoneSet ..).mp e))
  simp only [Finset.expect_add_distrib, ← Finset.expect_mul, ink_add] at q
  have err := (r.expect hw hb.good hv.good s).mul_moderate (ht.sub ht').abs
  rw [← glim_sub, ← glim_abs, ← glim_mul] at err
  rwa [ink_eq_zero.mpr err,add_zero] at q

variable {B : ∀ [Tick], Alphabet}
variable {σ : ∀ [Tick], Type} [∀ [Tick], Fintype σ] [∀ [Tick], Nonempty σ]

/-- Route from a layout to a band. `t` is a threshold per mode.
For a uniform threshold use `wave`. -/
theorem Steam.wave_avg {x : ∀ [Tick] (u : Band), σ → (L.slot s u).Flag A}
    {z : ∀ [Tick], L.F.board.Flag A}
    (hz : Steam (b.layout L s σ x) z)
    (hw : Often L.Works) (h : Linked L s b c)
    (hb : Journey L s b) (hc : Often c.Good)
    (hv : Bench L s.flip v) (d : Often (v.Within c))
    (p : ∀ [Tick], Port A B)
    {y : ∀ [Tick], (L.slot s.flip v).Flag B} (hy : Cheap y)
    (t : ∀ [Tick], σ → ℝ)
    (test : ∀ j : ∀ [Tick], σ, Fires b c
      (fun i => (L.slot s (b.cell i)).run p (x _ j)) y (t j)) :
    ink (𝔼 j, t j) ≤ dot ((L.atBand s.flip v).flag (L.F.board.run p z)) y := by
  refine le_trans ?_ (hz.send p hv _ (h.fastRow hb hc hv d) hy)
  have : glim ((b.layout L s σ x).send (zoneSet (Band.gap s b c)) p y) =
      glim (𝔼 j : σ, 𝔼 i, pool (zoneSet (Band.gap s b c))
        ((L.slot s (b.cell i)).run p (x _ j)) y) := by
    pulse
    rw [Finset.expect_comm,← Finset.expect_product',Finset.univ_product_univ]; rfl
  rw [ink_congr this]
  exact ink_avg_mono fun j => (test j).expect hw h hb hc hv d

theorem Steam.wave {x : ∀ [Tick] (u : Band), σ → (L.slot s u).Flag A}
    {z : ∀ [Tick], L.F.board.Flag A}
    (hz : Steam (b.layout L s σ x) z)
    (hw : Often L.Works) (h : Linked L s b c)
    (hb : Journey L s b) (hc : Often c.Good)
    (hv : Bench L s.flip v) (d : Often (v.Within c))
    (p : ∀ [Tick], Port A B)
    {y : ∀ [Tick], (L.slot s.flip v).Flag B} (hy : Cheap y)
    (t : ∀ [Tick], ℝ)
    (test : ∀ j : ∀ [Tick], σ, Fires b c
      (fun i => (L.slot s (b.cell i)).run p (x _ j)) y t) :
    ink t ≤ dot ((L.atBand s.flip v).flag (L.F.board.run p z)) y := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using
    hz.wave_avg hw h hb hc hv d p hy (fun _ => t) test

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
