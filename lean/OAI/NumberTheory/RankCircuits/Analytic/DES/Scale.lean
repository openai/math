module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Hue

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta Tally

/-- Compact normalized shape shelf. -/
structure Shelf (D : ℝ) (A : Band) : Prop where
  large : 10 ≤ D
  lo : D⁻¹ ≤ A.a
  hi : A.b ≤ D
  gap : D⁻¹ ≤ A.b - A.a
  ratio : A.b ≤ 2*A.a

def refBand : Band := ⟨1,1.5,by cash,by cash⟩

def shift (A : Band) (i : ℝ) := A.scale (exp i)

lemma shift_a (A : Band) (i : ℝ) : (shift A i).a = exp i * A.a := A.a_scale (exp_pos i)

lemma shift_b (A : Band) (i : ℝ) : (shift A i).b = exp i * A.b := A.b_scale (exp_pos i)

lemma shift_comp (A : Band) (i j : ℝ) :
    shift (shift A i) j = shift A (j+i) := by
  unfold shift
  rw [exp_add, A.scale_mul (exp_pos _) (exp_pos _)]

lemma shift_zero (A : Band) : shift A 0 = A := by simp [shift]

lemma shift_ell (A : Band) (i : ℝ) : (shift A i).ell = A.ell := A.ell_scale (exp_pos i)

lemma shift_mu (A : Band) (i : ℝ) : (shift A i).mu = A.mu / exp i := A.mu_scale (exp_pos i)

variable {A B : Band} {D M : ℝ}

lemma shelf_ref (h : 10 ≤ D) : Shelf D refBand := by
  refine ⟨h,?_,?_,?_,?_⟩ <;> simp only [refBand] <;> cash

lemma Shelf.mu_lo (h : Shelf D A) : D⁻¹^3 ≤ A.mu := by
  obtain ⟨_,_,_,_,_⟩ := h
  cash [A.lt,A.a⁻¹-D⁻¹,A.b⁻¹-D⁻¹,A.a⁻¹*A.b⁻¹*(A.b-A.a)] unfold [Band.mu]

lemma Shelf.mu_hi (h : Shelf D A) : A.mu ≤ D := by
  cash [A.pos', h.large,h.lo] unfold [Band.mu]

lemma Shelf.shift_ratio (h : Shelf D A) (i : ℝ) :
    (shift A i).b ≤ 2 * (shift A i).a := by
  rw [shift_a,shift_b]
  cash [h.ratio,exp_pos i]

lemma Shelf.far (h : Shelf D A) (g : Shelf D B) {i j : ℝ} (gap : 2 * D^2 ≤ j-i) :
    (shift A i).b < (shift B j).a ∧
    exp (-2*(j-i)) ≤ (shift A i).a / (shift B j).b := by
  have large := h.large
  have dec : D^2 < exp (j-i) := by cash [add_one_le_exp (j-i)]
  rw [shift_b,shift_b,shift_a,shift_a,
    show exp j = exp (j-i) * exp i from by rw [← exp_add, sub_add_cancel]]
  constructor
  · cash [h.hi,g.lo,exp_pos i,exp (j-i)*B.a - D]
  rw [le_div_iff₀ (mul_pos (mul_pos (exp_pos _) (exp_pos _)) B.pos'),
    neg_mul, exp_neg, two_mul, exp_add, mul_inv]
  cash [h.lo,g.hi,exp_pos i,(exp (j-i))⁻¹*B.b-D⁻¹,(exp (j-i))⁻¹*B.b*exp i]

/-- High shape tolerance. -/
def Close (A : Band) (i : ℝ) :=
  |A.a - 1| ≤ exp (-3*i) ∧ |A.b - 1.5| ≤ exp (-3*i)

lemma close_shift {i : ℝ}
    (ha : |A.a - exp i| ≤ exp (-2*i))
    (hb : |A.b - 1.5 * exp i| ≤ exp (-2*i)) :
    Close (shift A (-i)) i := by
  rw [Close, shift_a,shift_b,
    show -3*i = -i + -2*i by cash, exp_add, exp_neg]
  constructor <;> cash [exp_pos i]

lemma short_exp {i : ℝ} (h : 2 ≤ i) : exp (-3*i) ≤ 1/7 := by
  rw [neg_mul,exp_neg]
  cash [add_one_le_exp (3*i)]

lemma Close.shelf {i : ℝ} (h : Close A i) (hi : 2 ≤ i) (hd : 10 ≤ D) :
    Shelf D A := by
  constructor <;> cash [h.1,h.2,short_exp hi]

open DirSeries

def cut (j : ℝ) : Cut :=
  ⟨(through (2*j)).image Prod.fst, (through (2*j)).image Prod.snd⟩

def Cut.rect (c : Cut) : Finset PP := c.ps ×ˢ c.js

lemma cut_yes {q : PP} {j : ℝ} (h : q.y ≤ 2*j) : q ∈ (cut j).rect :=
  Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (mem_through.mpr h),
    Finset.mem_image_of_mem _ (mem_through.mpr h)⟩

lemma cut_log {j : ℝ} {p} (h : p ∈ (cut j).ps) : log p.val ≤ 2*j := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
  change PP at q
  change PNT.logp q.p ≤ _
  cash [mem_through.mp hq,q.k_pos,PNT.logp_pos q.p] unfold [PP.y]

/-- Positive times and their gaps ≥ L. -/
structure Gaps (L : ℝ) (t : Finset ℝ) : Prop where
  pos : ∀ i ∈ t, 0 < i
  gap : ∀ i ∈ insert 0 t, ∀ j ∈ t, i < j → L ≤ j - i

variable {L : ℝ} {t : Finset ℝ} {m : ℝ → ℕ} {i j : ℝ}

lemma Gaps.no (h : Gaps L t) : 0 ∉ t := fun h0 => (h.pos 0 h0).false

lemma Gaps.nn (h : Gaps L t) (hi : i ∈ insert 0 t) : 0 ≤ i :=
  (Finset.mem_insert.mp hi).elim Eq.ge (fun k => (h.pos i k).le)

lemma Gaps.le (h : Gaps L t) (hi : i ∈ t) : L ≤ i := by
  simpa using h.gap 0 (by simp) i hi (h.pos i hi)

lemma Gaps.next (h : Gaps L t) (hi : i ∈ insert 0 t)
    (hj : j ∈ insert 0 t) (lt : i < j) : j ∈ t :=
  (Finset.mem_insert.mp hj).resolve_left ((h.nn hi).trans_lt lt).ne'

lemma Gaps.mono (h : Gaps L t) {l} (le : l ≤ L) : Gaps l t :=
  ⟨h.pos,fun i hi j hj lt => le.trans (h.gap i hi j hj lt)⟩

def amp (m : ℝ → ℕ) (i : ℝ) := m i / exp (i/2)

def energyFee (t : Finset ℝ) (f : ℝ → ℝ) := ∑ i ∈ t, f i ^ 2 * i

def Dyad (i : ℝ) (n : ℕ) :=
  (∃ k : ℕ, n = 2^k) ∧
  exp (0.4*i) ≤ n ∧ (n : ℝ) ≤ 2 * exp (i/2)

structure Stock (M : ℝ) (t : Finset ℝ) (m : ℝ → ℕ) : Prop where
  low : 0 < m 0
  high : ∀ i ∈ t, Dyad i (m i)
  limit : (∑ i ∈ insert 0 t, amp m i) ≤ M

lemma amp_nn (m : ℝ → ℕ) (i) : 0 ≤ amp m i :=
  div_nonneg (Nat.cast_nonneg _) (exp_pos _).le

lemma amp_low (m : ℝ → ℕ) : amp m 0 = m 0 := by simp [amp]

lemma amp_sq (m : ℝ → ℕ) (i) : amp m i ^ 2 = (m i : ℝ)^2 * exp (-i) := by
  rw [amp, div_pow, sq (exp _), ← exp_add, add_halves, exp_neg, div_eq_mul_inv]

lemma Dyad.pos {n} (h : Dyad i n) : 0 < n := by cash [h.2.1, exp_pos (0.4*i)]


lemma south_nn (n : ℕ) (A : Band) : 0 ≤ south n A :=
  mul_nonneg (Nat.cast_nonneg _) A.mu_pos.le

lemma Shelf.south_amp (h : Shelf D A) (m : ℝ → ℕ) (hi : 0 ≤ i) :
    south (m i) (shift A i) ≤ D * amp m i := by
  rw [south, shift_mu, amp]
  have hle := exp_le_exp.mpr (show i/2 ≤ i by cash)
  cash [exp_pos (i/2),h.mu_hi,h.large,(exp i)⁻¹ - (exp (i/2))⁻¹,
    D / exp (i/2) - A.mu / exp i]

lemma Shelf.south_sq (h : Shelf D A) (m : ℝ → ℕ) (i : ℝ) :
    south (m i) (shift A i) ≤ D * amp m i ^ 2 := by
  rw [south, shift_mu, amp_sq, exp_neg]
  rcases Nat.eq_zero_or_pos (m i) with e|e
  · rw [e]
    cash
  cash [h.mu_hi, h.large, exp_pos i, D * (m i : ℝ)^2 - m i * A.mu]

lemma prior_sub : prior t j ⊆ insert 0 t := Finset.insert_subset_insert _ (Finset.filter_subset ..)

lemma Gaps.prior_lt (h : Gaps L t) (hj : j ∈ t) (hi : i ∈ prior t j) : i < j := by
  rcases Finset.mem_insert.mp hi with e | hi
  · exact e.trans_lt (h.pos j hj)
  exact (Finset.mem_filter.mp hi).2

lemma order_le (stock : Stock M t m) (g : Gaps L t) (hj : j ∈ t) :
    orderTotal m (prior t j) j ≤ M * exp (j/2) := by
  have sub : insert j (prior t j) ⊆ insert 0 t :=
    Finset.insert_subset (Finset.mem_insert_of_mem hj) prior_sub
  have le := (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => amp_nn m i)).trans stock.limit
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le (exp_pos (j/2)).le)
  rw [orderTotal, ← Finset.sum_insert (show j ∉ prior t j from fun h => (g.prior_lt hj h).false),
    Nat.cast_sum]
  focus_sum +ae
  intro i hi
  have : i ≤ j := (Finset.mem_insert.mp hi).elim Eq.le (fun h => (g.prior_lt hj h).le)
  have := exp_le_exp.mpr (show i/2 ≤ j/2 by cash)
  cash [exp_pos (i/2)] unfold [amp]

def shifted (b : ℝ → Band) (i : ℝ) := shift (b i) i

structure Shapes (D : ℝ) (t : Finset ℝ) (b : ℝ → Band) : Prop where
  shelf : ∀ i ∈ insert 0 t, Shelf D (b i)
  close : ∀ i ∈ t, Close (b i) i

namespace Shapes

variable {b : ℝ → Band}

lemma ordered (h : Shapes D t b) (g : Gaps (2*D^2) t) :
    Ordered (shifted b) (insert 0 t) where
  ratio i hi := (h.shelf _ hi).shift_ratio i
  sep i hi j hj lt := ((h.shelf _ hi).far (h.shelf _ hj)
    (g.gap i hi j (g.next hi hj lt) lt)).1

lemma large (h : Shapes D t b) : 10 ≤ D := (h.shelf 0 (by simp)).large

lemma span_le (h : Shapes D t b) (g : Gaps L t) (stock : Stock M t m) :
    spanU (shifted b) m t ≤ D * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left stock.limit (by cash [h.large]))
  unfold spanU
  focus_sum +ae
  exact fun i hi => (h.shelf i hi).south_amp m (g.nn hi)

lemma span_lo (h : Shapes D t b) (stock : Stock M t m) :
    D⁻¹^3 ≤ spanU (shifted b) m t := by
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => south_nn (m i) (shifted b i))
    (Finset.mem_insert_self 0 t))
  rw [shifted,shift_zero]
  cash [stock.low,(h.shelf 0 (by simp)).mu_lo,(b 0).mu_pos] unfold [south]

end Shapes

section
variable (K : Type) [Field K] [NumberField K]

private lemma outrun (D M : ℝ) (hd : 10 ≤ D) :
    ∀ᶠ j in atTop, M * exp (j/2) * (2*j) <
      D⁻¹^3 / d K * (exp j * D⁻¹) := by
  have hd' : 0 < D := by cash
  let c := D⁻¹^3 / d K * D⁻¹
  have hc : 0 < c := by cash [d_pos K]
  have tend : Tendsto (fun j => c * (exp (j/2) / (j/2))) atTop atTop := by
    have t := (tendsto_exp_div_pow_atTop 1).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
    simpa only [Function.comp_def, pow_one, id_eq] using t.const_mul_atTop hc
  filter_upwards [tend.eventually (eventually_gt_atTop (4*M)), eventually_gt_atTop 0]
    with j jh pos
  have : M * (2*j) < c * exp (j/2) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by cash)] at jh
    cash
  cash [exp_pos (j/2), show exp j = exp (j/2)*exp (j/2) by rw [← exp_add, add_halves], c]


lemma gearing (D M : ℝ) (hd : 10 ≤ D) :
    ∃ l : ℝ, ∀ {t m}, Gaps l t → Stock M t m →
      ∀ᶠ w in atTop,
        ∀ b : ℝ → Band, Shapes D t b →
        Ordered (shifted b) (insert 0 t) ∧
        ∀ j ∈ t, Ready K (shifted b) m (prior t j) j (cut j) (rate K (shifted b) m t) w := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 ((outrun K D M hd).and (eventually_ge_atTop (2*D^2)))
  refine ⟨l, ?_⟩
  intro t m g stock
  have wide : ∀ᶠ w in atTop, ∀ j ∈ t, ∃ T ≤ exp w,
      Safe K (radix ((cut j).unram K) (orderTotal m (prior t j) j)) T := by
    rw [eventually_all_finset]
    intro j hj
    obtain ⟨T,hT⟩ := safe_exists (K := K) (radix_pos ((cut j).unram K) (orderTotal m (prior t j) j))
    filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop T)] with w hw
    exact ⟨T,hw,hT⟩
  filter_upwards [wide] with w hw b shape
  have ord := shape.ordered (g.mono (hl l le_rfl).2)
  refine ⟨ord, ?_⟩
  intro j hj
  have hj' : j ∈ insert 0 t := Finset.mem_insert_of_mem hj
  have dpos := d_pos K
  have rlo : D⁻¹^3 / d K ≤ rate K (shifted b) m t :=
    div_le_div_of_nonneg_right (shape.span_lo stock) dpos.le
  refine ⟨ord.subset (Finset.insert_subset hj' prior_sub), fun i => g.prior_lt hj,
    by cash, ?_, hw _ hj⟩
  intro p hp
  rw [shifted, shift_a]
  refine lt_of_le_of_lt ?_ ((hl _ (g.le hj)).1.trans_le ?_)
  · cash [order_le stock g hj, cut_log (Finset.mem_filter.mp hp).1, g.pos _ hj]
  · gcongr
    · cash
    · exact (shape.shelf _ hj').lo

end

end OAI.NumberTheory.RankCircuits.DES
