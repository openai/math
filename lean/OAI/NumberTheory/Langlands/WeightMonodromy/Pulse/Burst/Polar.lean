module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Warm
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Game.Scan

/-!
# Polarized burst calculus and scans

`through`, `concat`: low digits decouple adjacent segments.

`Inter`: interleavable rows. This is a different way to
assemble a segment, based on stepped rather than contiguous
intervals, and demands a scan (see `Scan`) as a stronger
invariant.

`peel`: adding an earning deal with thermal equivalence of
outputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Burst

open MT

variable {W : Web} {K : GField} {s t : Set ℕ}
  {x y : Burst W K} {H : ℝ} {a b c n : ℕ}

lemma Clear.through (hx : x.Clear H b) (h : a ≤ b) : x.Clear H a :=
  fun m hm => (hx m hm).through h

variable [Calibrated W]

lemma Good.req (hx : x.Good s) (H n) : UsesCtx s (x.req H n) :=
  hx.good.pool.inf (Warm.usesCtx (hx.uses_dig n))

lemma Clear.add (hx : x.Clear H n) (hy : y.Clear H n) : (x+y).Clear H n := by
  intro m hm
  rw [dig_add]
  exact (hx m hm.1).add (hy m hm.2)

lemma clear_zero : Clear (0 : Burst W K) H n := by
  intro m _
  unfold dig
  rw [out_zero,map_zero]
  exact Warm.zero

lemma clear_none : x.Clear H 0 := fun _ _ => Warm.none

lemma gain_zero : gain (0 : Burst W K) H n = 0 := by
  rw [gain, clear_zero.req_eq, deal_zero, Deal.pool_zero, Deal.budget_zero, sub_zero]
  exact PriceAPI.top W.nonneg

lemma Polar.zero : Polar (0 : Burst W K) s H n n 0 :=
  ⟨le_rfl, Good.zero, clear_zero, by rw [gain_zero, sub_self, sub_self]⟩

lemma Polar.idle (h : a ≤ b) : Polar (0 : Burst W K) s H a b
    (bill W K H b - bill W K H a) :=
  ⟨h, Good.zero, clear_zero, by rw [gain_zero, sub_self]⟩

lemma gain_concat (hx : x.Good s) (hy : y.Good t) (hd : Disjoint s t)
    (hc : y.Clear H a) (hab : a ≤ b) :
    x.gain H a + y.gain H b ≤ (x+y).gain H b := by
  rw [gain, gain, gain, deal_add, Deal.budget_add, sub_add_sub_comm]
  apply sub_le_sub _ le_rfl
  refine PriceAPI.decouple W.nonneg ((hx.merge hy).req ..) (hx.req ..) (hy.req ..) hd ?_ ?_
  · rintro m ⟨⟨mx,my⟩,h⟩
    refine ⟨mx,?_⟩
    have hl : Warm m H ((x+y).dig a) := h.through hab
    rw [dig_add] at hl
    exact hl.left (hc m my)
  · rintro m ⟨⟨-,my⟩,h⟩ hot
    rw [dig_add] at h
    exact ⟨my, h.right (hot (hx.uses_dig b) H)⟩

lemma Polar.concat {p q} (hx : x.Polar s H a b p) (hy : y.Polar t H b c q)
    (hd : Disjoint s t) :
    (x+y).Polar (s ∪ t) H a c (p+q) := by
  refine ⟨hx.le.trans hy.le, hx.good.merge hy.good,
    hx.clear.add (hy.clear.through hx.le), ?_⟩
  refine le_trans ?_ (gain_concat hx.good hy.good hd hy.clear hy.le)
  linarith only [hx.bound,hy.bound]

/-! ## Peeling -/

open NumberField

def Close (H : ℝ) (n : ℕ) (x y : Burst W K) : Prop :=
  ∀ m, y.deal.pool m → Warm m H (y.dig n - x.dig n)

omit [Calibrated W] in
lemma Close.through (h : Close H n x y) (ha : a ≤ n) : Close H a x y := by
  intro m my
  specialize h m my
  unfold dig at *
  rw [← map_sub] at h ⊢
  exact h.through ha

omit [Calibrated W] in
lemma Close.add_right (h : Close H n x y) (z : Burst W K) :
    Close H n (x+z) (y+z) := by
  intro m my
  rw [dig_add,dig_add,add_sub_add_right_eq_sub]
  exact h m my.1

lemma Close.clear (h : Close H n x y) (hx : x.Clear H n) (hp : y.deal.pool ≤ x.deal.pool) :
    y.Clear H n := by
  intro m my
  simpa only [sub_add_cancel] using (h m my).add (hx m (hp m my))

lemma Close.gain {s t u : Set ℕ} (h : Close H n x y) (hx : x.Good s) (hy : y.Good t)
    {d : Deal W} (he : y.deal = x.deal + d) {q} (hd : d.Earn u q)
    (hu : Disjoint s u) :
    x.gain H n - q ≤ y.gain H n := by
  have earn := hd (x.req H n) ((hx.req ..).mono hu.le_compl_right)
  have hprice : price W.δ (x.req H n ⊓ d.pool) ≤ price W.δ (y.req H n) := by
    apply PriceAPI.mono W.nonneg (hy.req ..)
    rintro m ⟨my,hy⟩
    have hz := h m my
    rw [he] at my
    exact ⟨⟨my.1, by simpa only [sub_sub_cancel] using hy.sub hz⟩, my.2⟩
  rw [Burst.gain,Burst.gain,he,Deal.budget_add]
  unfold Δ at earn
  linarith only [earn,hprice]

/-- The extension from x to y is peelable through n digits
(up to loss q). -/
structure Peel (x y : Burst W K) (s t : Set ℕ) (H : ℝ) (n : ℕ) (q : ℝ) : Prop where
  step : ∃ d, y.deal = x.deal + d ∧ d.Step s t q
  uses : Uses t y.out
  close : Close H n x y

namespace Peel

variable {q : ℝ}

lemma good (h : x.Peel y s t H n q) (hx : x.Good s) : y.Good t := by
  obtain ⟨_,he,hd⟩ := h.step
  refine ⟨?_, h.uses⟩
  rw [he]
  exact (hx.good.mono hd.st).add hd.good

lemma clear (h : x.Peel y s t H n q) (hx : x.Clear H a) (ha : a ≤ n) :
    y.Clear H a := by
  obtain ⟨_,he,_⟩ := h.step
  exact (h.close.through ha).clear hx (by rw [he]; exact inf_le_left)

lemma gain (h : x.Peel y s t H n q) (hx : x.Good s) :
    x.gain H n - q ≤ y.gain H n := by
  obtain ⟨_,he,hd⟩ := h.step
  exact h.close.gain hx (h.good hx) he hd.earn disjoint_sdiff_self_right

lemma polar (h : x.Peel y s t H n q) {p} (hx : x.Polar s H a n p) :
    y.Polar t H a n (p+q) :=
  ⟨hx.le,h.good hx.good,h.clear hx.clear hx.le,
   by rw [← sub_sub]; exact (sub_le_sub hx.bound le_rfl).trans (h.gain hx.good)⟩

end Peel

/-! ## Scans -/

def game (W : Web) [Calibrated W] (K : GField) (H : ℝ) (n : ℕ) : Game (Burst W K) where
  n := n
  price := (·.gain H n)
  valid s a x := x.Good s ∧ x.Clear H a
  valid_mono h hs ha := ⟨h.1.mono hs, h.2.through ha⟩
  valid_add hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  valid_zero _ _ := ⟨Good.zero,clear_zero⟩
  price_zero := gain_zero.ge
  price_add hd hx hy := gain_concat hx.1 hy.1 hd hy.2 le_rfl

/-- Scan from digit `a` to `n`, active only on digit set `D`, for
final gain at least `g`. In particular this yields polarization for
`[a,n)` with loss equal to bill increment minus `g`. -/
abbrev Inter (x : Burst W K) (s : Set ℕ) (H : ℝ) (n : ℕ)
    (D : Set ℕ) (a : ℕ) (g : ℝ) : Prop :=
  (game W K H n).Scan s D a x g

variable {D : Set ℕ} {g : ℝ}

lemma Inter.good (h : x.Inter s H n D a g) : x.Good s :=
  h.valid.left

lemma Inter.clear (h : x.Inter s H n D a g) : x.Clear H a :=
  h.valid.right

lemma Inter.polar (h : x.Inter s H n D a g)
    {L} (hle : bill W K H n - bill W K H a - L ≤ g) :
    x.Polar s H a n L :=
  ⟨h.le,h.good,h.clear,hle.trans h.price⟩

lemma Inter.done (hx : x.Good s) (hc : x.Clear H n) (hg : g ≤ x.gain H n) :
    x.Inter s H n D n g :=
  Game.Scan.done ⟨hx,hc⟩ hg

lemma Inter.active (ha : a < n) (hd : a ∈ D) (hx : x.Good s) (hc : x.Clear H a)
    {q} (hy : y.Inter s H n D (a+1) q)
    (h : ∀ z : Burst W K, z.Good sᶜ → z.Clear H (a+1) →
      g - q + (y+z).gain H n ≤ (x+z).gain H n) :
    x.Inter s H n D a g :=
  Game.Scan.active ha hd ⟨hx,hc⟩ hy (fun z hz => h z hz.1 hz.2)

lemma Peel.inter {q} (h : x.Peel y s t H n q) (hx : x.Inter s H n D a g) :
    y.Inter t H n D a (g-q) := by
  obtain ⟨d,he,hd⟩ := h.step
  have hg := h.good hx.good
  refine (hx.widen hd.st).change ⟨hg,h.clear hx.clear hx.le⟩ ?_ ?_
  · intro ha han
    exact ⟨hg,h.clear (hx.next_valid ha han).2 ha⟩
  · intro z hz
    change g - q - g + (x+z).gain H n ≤ (y+z).gain H n
    have hdz : (y+z).deal = (x+z).deal + d := by
      rw [deal_add,deal_add,he,add_right_comm]
    rw [sub_right_comm, sub_self, zero_sub, neg_add_eq_sub]
    apply (h.close.add_right z).gain (hx.good.merge hz.1) (hg.merge hz.1) hdz hd.earn
    exact disjoint_sdiff_self_right.union_left
      (disjoint_compl_left.mono_right Set.sdiff_subset)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Burst
