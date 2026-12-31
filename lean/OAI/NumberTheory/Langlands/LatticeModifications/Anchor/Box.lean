module

public import OAI.NumberTheory.Langlands.LatticeModifications.Convex
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Products of point boxes (P4 `contact:box`)

Abstract finite grid calculation in the pressure lattice.
For the *upper* inclusion it suffices to peel **one** slot:
a delay of `t` from the first slot pays for lowering the
second box before applying its unary bound.

`Grid.pair_upper` allows finite tests: it gives membership
in any ideal containing the indicated rectangles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anchor

open Set

variable {A : Type*} [Lattice A] [OrderBot A] [Ranked A] [Lowers A]

/-- Full straight bar of width `w`. -/
def Full (k : A) (w : ℝ) : Prop :=
  ∃ r : ℝ, ∀ t : ℝ, 0 ≤ t → gap (lower t k) ⊥ = max (w - t) 0 * r

theorem le_of_lower_le_of_clip_ge {x z k : A} {t : ℝ}
    (hx : x ≤ k) (hz : z ≤ k)
    (hc : clip k ⊥ t ≤ clip z ⊥ t)
    (hl : lower t x ≤ lower t z) : x ≤ z := by
  have h := (clip_mono_left (sup_le hx hz) ⊥ t).trans hc
  rw [clip, lower_sup, sup_eq_right.mpr hl, clip] at h
  rw [sub_le_sub_iff_right, gap_eq, gap_eq, sup_bot_eq, sup_bot_eq,
    sub_le_sub_iff_right] at h
  rw [← gap_nonpos, gap_eq]
  exact sub_nonpos.mpr h

theorem Full.peel {k x z : A} {a b t w : ℝ}
    (hk : Full k w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hw : a + b + t ≤ w)
    (hx : lower a x ≤ lower a k) (hz : z ≤ k)
    (hl : lower (t + a) x ≤ lower (t + a) z)
    (he : lower b k ≤ z) : lower a x ≤ lower a z := by
  rw [lower_add ht ha, lower_add ht ha] at hl
  refine le_of_lower_le_of_clip_ge hx (lower_mono _ hz) ?_ hl
  refine le_trans ?_ (clip_mono_left (lower_mono a he) ⊥ t)
  obtain ⟨r, h⟩ := hk
  have clip_eq (u : ℝ) (hu : 0 ≤ u) (hwu : u + t ≤ w) :
      clip (lower u k) ⊥ t = t * r := by
    rw [clip, ← lower_add ht hu, h u hu, h _ (add_nonneg ht hu),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  rw [← lower_add ha hb, clip_eq _ ha (by linarith), clip_eq _ (add_nonneg ha hb) hw]

/-- One unary box at aperture `j` and depth `d`.
`K v` is the jet of order `v` taken through the same window `j*d`. -/
structure Grid (x : A) (K : ℝ → A) (j d : ℝ) : Prop where
  aperture : 0 < j
  depth : 0 < d
  more : MonotoneOn K (Ioc 0 j)
  full ⦃v⦄ : v ∈ Ioc 0 j → Full (K v) (j * d)
  contain ⦃v⦄ : v ∈ Ioc 0 j →
    lower ((j - v) * d) x ≤ lower ((j - v) * d) (K v)
  deliver ⦃v⦄ : v ∈ Ioc 0 j → lower (v * d) (K v) ≤ x

private theorem reach (j δ : ℝ) (hj : 0 < j) (hδ : 0 < δ)
    (P : ℝ → Prop)
    (base : ∀ v ∈ Ioc 0 j, v < δ → P v)
    (step : ∀ {u v}, u ∈ Ioc 0 j → v ∈ Ioc 0 j → u < v → v < u + δ → P u → P v) :
    P j := by
  obtain ⟨n, hn⟩ := exists_nat_gt (j / (δ / 2))
  suffices ∀ n : ℕ, ∀ v ∈ Ioc 0 j, v < n * (δ / 2) → P v from
    this n j ⟨hj, le_rfl⟩ ((div_lt_iff₀ (by linarith : 0 < δ / 2)).mp hn)
  intro m
  induction m with
  | zero =>
    rintro v ⟨hv,_⟩ hv'
    rw [Nat.cast_zero, zero_mul] at hv'
    exact (lt_asymm hv hv').elim
  | succ m ih =>
    rintro v hv hv'
    by_cases h : v < δ
    · exact base _ hv h
    let u := v - δ / 2
    have huv : u < v := by unfold u; linarith
    have hu : u ∈ Ioc 0 j := ⟨by unfold u; linarith, huv.le.trans hv.2⟩
    refine step hu hv huv (by unfold u; linarith) (ih _ hu ?_)
    rw [Nat.cast_succ] at hv'
    unfold u
    linarith only [hv']

variable {x : A} {K : ℝ → A} {j d : ℝ}

theorem Grid.last (g : Grid x K j d) : j ∈ Ioc 0 j := ⟨g.aperture,le_rfl⟩

theorem Grid.bound (g : Grid x K j d) : x ≤ K j := by simpa using g.contain g.last

theorem Grid.cap (g : Grid x K j d) {v : ℝ} (hv : v ∈ Ioc 0 j) : K v ≤ K j :=
  g.more hv g.last hv.2

theorem Grid.peel (g : Grid x K j d) (Good : A → Prop)
    (down : ∀ {p q}, p ≤ q → q ≤ K j → Good q → Good p)
    (join : ∀ {p q}, p ≤ K j → q ≤ K j → Good p → Good q → Good (p ⊔ q))
    {δ : ℝ} (hδ : 0 < δ)
    (parts : ∀ {u v : ℝ}, v ∈ Ioc 0 j → 0 ≤ u → u < v → v < u + δ →
      Good (lower (u * d) (K v))) : Good x := by
  let P v := ∃ z ≤ K v, Good z ∧ lower ((j - v) * d) x ≤ lower ((j - v) * d) z
  suffices P j by
    obtain ⟨z,hz,hg,hx⟩ := this
    exact down (by simpa using hx) hz hg
  refine reach _ _ g.aperture hδ P ?_ ?_
  · intro v hv hv'
    exact ⟨K v, le_rfl, by simpa using parts hv le_rfl hv.1 (by simpa), g.contain hv⟩
  · rintro u v hu hv huv hv' ⟨z,hz,hg,hx⟩
    have h : z ⊔ lower (u * d) (K v) ≤ K v :=
      sup_le (hz.trans (g.more hu hv huv.le)) (lower_le ..)
    refine ⟨_, h, join (hz.trans (g.cap hu)) ((lower_le ..).trans (g.cap hv))
      hg (parts hv hu.1.le huv hv'), ?_⟩
    refine (g.full hv).peel (mul_nonneg (sub_nonneg.mpr hv.2) g.depth.le)
      (mul_nonneg hu.1.le g.depth.le)
      (mul_nonneg (sub_nonneg.mpr huv.le) g.depth.le)
      ?_ (g.contain hv) h ?_ le_sup_right
    · exact le_of_eq (by ring)
    · rw [show (v-u)*d + (j-v)*d = (j-u)*d by ring]
      exact hx.trans (lower_mono _ le_sup_left)

variable {B C : Type*} [Lattice B] [OrderBot B] [Ranked B] [Lowers B]
  [Lattice C] [Ranked C] [Lowers C]
  {y : B} {L : ℝ → B}

/-- The part of the tensor operations needed for the two box inclusions.
No global compatibility is needed outside the bounded caps. -/
structure Couples (φ : A → B → C) (k : A) (l : B) : Prop where
  mono ⦃p q : A⦄ ⦃r s : B⦄ : p ≤ q → r ≤ s → q ≤ k → s ≤ l → φ p r ≤ φ q s
  join ⦃p q : A⦄ ⦃r : B⦄ : p ≤ k → q ≤ k → r ≤ l → φ (p ⊔ q) r = φ p r ⊔ φ q r
  left (t : ℝ) ⦃p : A⦄ ⦃r : B⦄ : p ≤ k → r ≤ l → lower t (φ p r) = φ (lower t p) r
  right (t : ℝ) ⦃p : A⦄ ⦃r : B⦄ : p ≤ k → r ≤ l → lower t (φ p r) = φ p (lower t r)

variable {φ : A → B → C}

/-- Upper (`contact:box`). -/
theorem Grid.pair_upper (g : Grid x K j d) (h : Grid y L j d)
    (t : Couples φ (K j) (L j))
    {j' : ℝ} (hj : j < j')
    (Ok : C → Prop) (down : ∀ {p q}, p ≤ q → Ok q → Ok p)
    (join : ∀ {p q}, Ok p → Ok q → Ok (p ⊔ q))
    (parts : ∀ a ∈ Ioc 0 j, ∀ b ∈ Ioc 0 j, a + b < j' → Ok (φ (K a) (L b))) :
    Ok (φ x y) := by
  refine g.peel (fun p => Ok (φ p y)) ?_ ?_ (sub_pos.mpr hj) ?_
  · exact fun hp hq => down (t.mono hp le_rfl hq h.bound)
  · intro p q hp hq op oq
    rw [t.join hp hq h.bound]
    exact join op oq
  · intro u v hv hu huv huv'
    rw [← t.left _ (g.cap hv) h.bound, t.right _ (g.cap hv) h.bound]
    have hb : j-u ∈ Ioc 0 j := ⟨sub_pos.mpr (huv.trans_le hv.2), sub_le_self _ hu⟩
    have contain := h.contain hb
    rw [sub_sub_cancel] at contain
    exact down (t.mono le_rfl (contain.trans (lower_le ..)) (g.cap hv) (h.cap hb))
      (parts v hv _ hb (by linarith only [huv']))

/-- Lower (`contact:box`). The lowering is the desired prefix
when through families are compatible. -/
theorem Grid.pair_lower (g : Grid x K j d) (h : Grid y L j d)
    (t : Couples φ (K j) (L j))
    {a b : ℝ} (ha : a ∈ Ioc 0 j) (hb : b ∈ Ioc 0 j) :
    lower ((a+b) * d) (φ (K a) (L b)) ≤ φ x y := by
  rw [add_mul, lower_add (mul_nonneg ha.1.le g.depth.le) (mul_nonneg hb.1.le g.depth.le),
    t.right _ (g.cap ha) (h.cap hb), t.left _ (g.cap ha) ((lower_le ..).trans (h.cap hb))]
  exact t.mono (g.deliver ha) (h.deliver hb) g.bound h.bound

/-- A finite cofinal grid with slack. Can be fixed independently of all pressure data. -/
def GridSet (j j' : ℝ) (s : Finset (ℝ × ℝ)) : Prop :=
  (∀ p ∈ s, p.1 ∈ Ioc 0 j ∧ p.2 ∈ Ioc 0 j ∧ p.1+p.2 < j') ∧
    ∀ a ∈ Ioc 0 j, ∀ b ∈ Ioc 0 j, a + b < (j+j')/2 → ∃ p ∈ s, a ≤ p.1 ∧ b ≤ p.2

theorem gridSet {j j' : ℝ} (hj : 0 < j) (h : j < j') :
    ∃ s, GridSet j j' s := by
  let P (v : ℝ) := ∃ s : Finset (ℝ × ℝ),
    (∀ p ∈ s, p.1 ∈ Ioc 0 j ∧ p.2 ∈ Ioc 0 j ∧ p.1+p.2 < j') ∧
    ∀ a ∈ Ioc 0 v, ∀ b ∈ Ioc 0 j, a + b < (j+j')/2 → ∃ p ∈ s, a ≤ p.1 ∧ b ≤ p.2
  refine reach j ((j'-j)/2) hj (by linarith) P ?_ ?_
  · exact fun v hv Hv =>
      ⟨{(v,j)}, by simpa [hv.1,hv.2,hj] using (show v + j < j' by linarith),
        fun _ ha _ hb _ => ⟨_,Finset.mem_singleton_self _,ha.2,hb.2⟩⟩
  · rintro u v hu hv - huv ⟨s,fit,cover⟩
    refine ⟨insert (v,min j ((j+j')/2-u)) s, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|m
      · exact ⟨hv, ⟨lt_min hj (by linarith [hu.2]),min_le_left ..⟩,
          lt_of_le_of_lt (add_le_add_right (min_le_right ..) _) (by linarith)⟩
      · exact fit p m
    · intro a ha b hb g
      rcases le_total a u with e|e
      · obtain ⟨p,m,ab⟩ := cover a ⟨ha.1,e⟩ b hb g
        exact ⟨p,Finset.mem_insert_of_mem m,ab⟩
      · exact ⟨_,Finset.mem_insert_self ..,ha.2,le_min hb.2 (by linarith)⟩

theorem Grid.pair_le [OrderBot C]
    (g : Grid x K j d) (h : Grid y L j d)
    (t : Couples φ (K j) (L j))
    {j' : ℝ} (hj : j < j') {s} (hs : GridSet j j' s) :
    φ x y ≤ s.sup fun p => φ (K p.1) (L p.2) := by
  refine g.pair_upper h t (show j < (j+j')/2 by linarith) (· ≤ _) le_trans sup_le ?_
  intro a ha b hb w
  obtain ⟨p,m,h₁,h₂⟩ := hs.2 a ha b hb w
  obtain ⟨u,v,_⟩ := hs.1 p m
  exact Finset.le_sup_of_le m (t.mono (g.more ha u h₁) (h.more hb v h₂)
    (g.cap u) (h.cap v))

end OAI.NumberTheory.Langlands.LatticeModifications.Anchor

/-!
# Recovery by finite anchors

Pressure-lattice core of `contact:anchors` (P4).
One takes the prefix after summing the test images. Long-window recovery
uses convexity (so it doesn't require choosing elementary bases).
For geometric applications, the tests index interior rectangles;
the `Anchored` hypothesis is provided by covering the contact displacement
using finitely many boxes (`Span`, `Grid.pair_upper`).

`delay` will also be applied **before** taking any speed limit,
to get the inequality at growing widths.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anchor

variable {A : Type*} [Lattice A] [OrderBot A]
  {ι : Type*} {tests : ι → A}

/-- Span by a finite family of tests. -/
def Span (tests : ι → A) (x : A) : Prop := ∃ s : Finset ι, x ≤ s.sup tests

theorem Span.mono {x y : A} (h : x ≤ y) : Span tests y → Span tests x
  | ⟨s, hs⟩ => ⟨s, h.trans hs⟩

theorem Span.join {x y : A} : Span tests x → Span tests y → Span tests (x ⊔ y) := by
  classical
  rintro ⟨s,h⟩ ⟨t,g⟩
  exact ⟨s ∪ t, by rw [Finset.sup_union]; exact sup_le_sup h g⟩

theorem Span.singleton (tests : ι → A) (i : ι) : Span tests (tests i) :=
  ⟨{i}, by rw [Finset.sup_singleton]⟩

theorem Span.many {κ : Type*} (s : Finset κ) (x : κ → A)
    (hx : ∀ i ∈ s, Span tests (x i)) : Span tests (s.sup x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact ⟨∅, bot_le⟩
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact join (hx i (Finset.mem_insert_self ..))
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

variable [Ranked A] {x : A} {K : ℝ → ι → A}

/-- Availability of finite tests capturing a given displacement,
at arbitrarily large intermediate windows. See also `Span`. -/
def Anchored (x : A) (K : ℝ → ι → A) : Prop :=
  ∀ H : ℝ, ∀ ε > 0, ∃ b > H, ∃ y, Span (K b) y ∧ gap x y < ε

variable [Lowers A]

theorem Anchored.capture (hx : Anchored x K)
    (h H ε : ℝ) (hε : 0 < ε) :
    ∃ b > H, ∃ s : Finset ι, clip x ⊥ h < clip (s.sup (K b)) ⊥ h + ε := by
  obtain ⟨b,hb,y,⟨s,hs⟩,g⟩ := hx H ε hε
  refine ⟨b,hb,s, (clip_triangle x y ⊥ h).trans_lt ?_⟩
  rw [add_comm]
  exact add_lt_add_of_le_of_lt (clip_mono_left hs ..) ((clip_le ..).trans_lt g)

theorem Anchored.clip_le (hx : Anchored x K) {h r : ℝ}
    (hb : ∀ b > h, ∀ s : Finset ι, clip (s.sup (K b)) ⊥ h ≤ r) :
    clip x ⊥ h ≤ r := by
  by_contra! g
  obtain ⟨b,hb',s,hs⟩ := hx.capture h h _ (sub_pos.mpr g)
  linarith only [hs, hb b hb' s]


/-- Reading the sum in a longer window (`contact:delay`). -/
theorem delay {h b W : ℝ} (hh : 0 < h) (hW : b < W) (hp : 0 < W)
    {z : A} (hz : lower (W - b) z = x) :
    (1 - b/W) * (clip x ⊥ h / h) ≤ gap z ⊥ / W := by
  have hb := sub_pos.mpr hW
  have hw : W-b < h+(W-b) := lt_add_of_pos_left _ hh
  have mono := (convexOn_iff_slope_mono_adjacent.mp
    (convexOn_gap_lower z ⊥)).2 (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl)
      (add_nonneg hh.le hb.le) hb hw
  rw [lower_zero, sub_zero, add_sub_cancel_right, lower_add hh.le hb.le, hz] at mono
  rw [div_le_div_iff₀ hb hh] at mono
  rw [one_sub_div hp.ne', div_mul_div_comm,
    mul_comm W h, ← div_div, div_le_div_iff_of_pos_right hp,
    div_le_iff₀ hh, clip]
  linarith only [mono, mul_nonneg (gap_nonneg x ⊥) hh.le]

theorem lower_many (t : ℝ) (s : Finset ι) (x y : ι → A)
    (h : ∀ i, lower t (x i) = y i) :
    lower t (s.sup x) = s.sup y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, lower_sup, h, ih]

/-- A finite receipt for a lower bound `r` on image length per width.
Produced by `Anchored.receipt`, used in `Receipt.recovers`. -/
structure Receipt (K : ℝ → ι → A) (h r b : ℝ) (s : Finset ι) : Prop where
  pos : 0 < h
  width : h < b
  rate : r ≤ clip (s.sup (K b)) ⊥ h / h

/-- Assume pressure bounds:
* clipping at `h` gives the displacement at a smaller aperture;
* this smaller displacement has length bounded by the smaller forecast `F₀`;
* forecast increment ≥`h * B₀`.

Then we get the lower bound with deficit
`F - (actual length)` as in `contact:anchors`. -/
theorem Anchored.receipt (hx : Anchored x K) {h F F₀ B₀ η : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hfore : h * B₀ ≤ F - F₀)
    (hclip : gap (lower h x) ⊥ ≤ F₀) :
    ∃ b s, Receipt K h (B₀ - (F - gap x ⊥) / h - η) b s := by
  obtain ⟨b,hb,s,hs⟩ := hx.capture h h _ (mul_pos hh hη)
  refine ⟨b,s,hh,hb,?_⟩
  rw [le_div_iff₀ hh, sub_mul, sub_mul, div_mul_cancel₀ _ hh.ne']
  unfold clip at hs ⊢
  linarith only [hs, hclip, hfore]

theorem Receipt.recovers {h r b W : ℝ} {s : Finset ι} (recall : Receipt K h r b s)
    (hW : b < W) (hjoint : ∀ i, lower (W-b) (K W i) = K b i) :
    (1 - b/W) * max r 0 ≤ gap (s.sup (K W)) ⊥ / W := by
  have hp := recall.pos.trans (recall.width.trans hW)
  have hd := delay recall.pos hW hp (lower_many _ s _ _ hjoint)
  refine le_trans (mul_le_mul_of_nonneg_left (max_le recall.rate
    (div_nonneg (clip_nonneg ..) recall.pos.le)) ?_) hd
  rw [one_sub_div hp.ne']
  exact div_nonneg (sub_nonneg.mpr hW.le) hp.le

end OAI.NumberTheory.Langlands.LatticeModifications.Anchor
