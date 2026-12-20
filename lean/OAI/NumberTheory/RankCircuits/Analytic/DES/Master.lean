module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Scale

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Tally Zeta

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S : Scene} {P : Setup F S}

def baseW (K : Type) [Field K] [NumberField K] (w : ℝ) :=
  d K * (w - rdLog K/2)

structure CoarseItem (ι : K →+* F) (C w i : ℝ) (n : ℕ)
    (A : Band) (x : Batch P K) : Prop where
  close : Close A i
  cube : x.Cube (w+i)
  tag : x.Tagged ι (shift A i) n
  entropy : baseW K (w+i) - n * (shift A i).ell - exp (-i) ≤ x.e
  excess : x.excess (shift A i) n ≤ C * n^2 * exp (-i) * i

variable {ι : K →+* F}

lemma items (h : Coarse P ι) :
    ∃ C L : ℝ, 0 ≤ C ∧ 2 ≤ L ∧ ∀ i ≥ L, ∀ n, Dyad i n →
      ∀ᶠ w in atTop, ∃ A, ∃ x : Batch P K, CoarseItem ι C w i n A x := by
  obtain ⟨C,h⟩ := h
  obtain ⟨L,h⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and h)
  refine ⟨|C|,L,abs_nonneg _,(h L le_rfl).1,?_⟩
  intro i hi n hn
  filter_upwards [(tendsto_atTop_add_const_right _ i tendsto_id).eventually
    ((h i hi).2 n hn.1 hn.2.1 hn.2.2)] with w hw
  obtain ⟨B,x,ha,hb,c,t,e,f⟩ := hw
  refine ⟨shift B (-i), x, close_shift ha hb, c, ?_, ?_, ?_⟩ <;>
    rw [shift_comp, add_neg_cancel,shift_zero]
  · exact t
  · exact e
  · have : 0 ≤ i := by cash [(h i hi).1]
    exact f.trans (by gcongr; exact le_abs_self _)

/-- Low entropy deviation factor. -/
def dev (w : ℝ) (x : Batch P K) := 1 + |x.e - d K * w|

lemma dev_ge (w : ℝ) (x : Batch P K) : 1 ≤ dev w x := by cash unfold [dev]

/-- Error constants. -/
def guardFee (K : Type) [Field K] [NumberField K] (C D M : ℝ) :=
  d K * C + D * (1 + d K + d K * |rdLog K|) + D*M*(1+2*d K)

def debited (A : Band) (n : ℕ) (U : ℝ) :=
  n * A.ell * (U - south n A)

lemma low_price (x : Batch P K) (A : Band) (n : ℕ) (U : ℝ) (h : south n A ≤ U) :
    d K * point (U/d K) x - debited A n U ≤
      d K * x.excess A n - (U - south n A) * x.e := by
  cash [d_pos K, A.ell_pos] unfold [point, debited, Batch.excess, d, south]

variable {C D M w : ℝ} {m : ℝ → ℕ} {t : Finset ℝ} {a : ℝ → ℝ}

lemma high_price (hc : 0 ≤ C)
    {i : ℝ} {A : Band} {x : Batch P K} (z : Batch P K)
    (hi : 1 ≤ i) (hm : 0 < m i)
    (item : CoarseItem ι C w i (m i) A x) (hs : Shelf D A)
    (U : ℝ) (lo : south (m i) (shift A i) ≤ U) (hi' : U ≤ D*M) :
    d K * (point (U/d K) x + U/d K * paid K w i) - debited (shift A i) (m i) U ≤
      south (m i) (shift A i) * z.e + guardFee K C D M * dev w z * (amp m i ^ 2 * i) := by
  let s := south (m i) (shift A i)
  let T := dev w z * (amp m i ^ 2 * i)
  have dpos := d_pos K
  have sn : 0 ≤ s := south_nn ..
  have dge := dev_ge w z
  have tp : amp m i ^ 2 * i ≤ T := by cash
  have hdist : baseW K (w+i) - z.e ≤
      (1 + d K + d K * |rdLog K|) * (dev w z * i) := by
    cash [dev w z*i-i, dev w z*i-dev w z] unfold [baseW,dev]
  have h₁ : s * baseW K (w+i) ≤
      s * z.e + D * (1 + d K + d K * |rdLog K|) * T := by
    rw [← sub_le_iff_le_add', ← mul_sub]
    refine (mul_le_mul_of_nonneg_left hdist sn).trans ?_
    cash [hs.south_sq m i]
  have h₂ : (U-s)*exp (-i) + U*(2*d K)*exp (-i) ≤ D*M*(1+2*d K)*T := by
    have e : exp (-i) ≤ T := by
      refine le_trans ?_ tp
      rw [amp_sq]
      cash [exp_pos (-i), (m i : ℝ)^2-1]
    cash [exp_pos (-i), (D*M-U)*(1+2*d K)]
  have e : x.excess (shift A i) (m i) ≤ C*T := by
    refine item.excess.trans ?_
    rw [mul_assoc C, ← amp_sq]
    cash
  have bound := mul_le_mul_of_nonneg_left item.entropy (sub_nonneg.mpr lo)
  have cost : paid K w i = baseW K (w+i) + 2*d K*exp (-i) := by
    cash unfold [paid,baseW,d]
  rw [cost]
  cash only [bound,e,h₁,h₂,dpos,T,
      U*(baseW K (w+i)+2*d K*exp (-i))]
    unfold [d,south,guardFee,debited,point,Batch.excess]

lemma span_one (b : ℝ → Band) (m : ℝ → ℕ) {i : ℝ} (hi : i ∈ insert 0 t) :
    south (m i) (b i) ≤ spanU b m t :=
  Finset.single_le_sum (fun _ _ => south_nn ..) hi

lemma tray_price {b : ℝ → Band} {x : ℝ → Batch P K}
    (hc : 0 ≤ C) (g : Gaps 1 t) (stock : Stock M t m)
    (sh : Shapes D t b)
    (item : ∀ i ∈ t, CoarseItem ι C w i (m i) (b i) (x i)) :
    d K * tray (rate K (shifted b) m t) w x t -
        ∑ i ∈ insert 0 t, debited (shifted b i) (m i) (spanU (shifted b) m t) ≤
      d K * (x 0).excess (b 0) (m 0) +
        guardFee K C D M * dev w (x 0) * energyFee t (amp m) := by
  rw [tray, Finset.sum_insert g.no, mul_add, add_sub_add_comm]
  have lo := low_price (x 0) _ _ _ (span_one (shifted b) m (Finset.mem_insert_self 0 t))
  refine (add_le_add_left lo _).trans ?_
  have eq : spanU (shifted b) m t - south (m 0) (shifted b 0) =
      ∑ i ∈ t, south (m i) (shifted b i) := by
    rw [spanU, Finset.sum_insert g.no, add_sub_cancel_left]
  rw [eq, show shifted b 0 = b 0 from shift_zero _, sub_add_eq_add_sub,
      add_sub_assoc, add_le_add_iff_left, sub_le_iff_le_add', energyFee]
  focus_sum +ae
  intro i hi
  have hi' := Finset.mem_insert_of_mem (b := (0:ℝ)) hi
  exact high_price hc (x 0) (g.le hi) (stock.high _ hi).pos (item i hi) (sh.shelf _ hi') _
    (span_one (shifted b) m hi') (sh.span_le g stock)

def payPairs (t : Finset ℝ) (f : ℝ → ℝ) (r : ℝ → ℝ → ℝ) :=
  ∑ p ∈ pairs (insert 0 t), f p.1 * f p.2 * r p.1 p.2

def preScaled (K : Type) [Field K] [NumberField K]
    (b : ℝ → Band) (a : ℝ → ℝ) (i j : ℝ) :=
  exp (i/2) * exp (j/2) *
    pre K (cut j) (a i * a j) (shifted b i) (shifted b j)

variable [IsGalois ℚ K] [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]

theorem master (coarse : Coarse P ι) (D M : ℝ) (hd : 10 ≤ D) (hm : 0 ≤ M) :
    ∃ C L : ℝ, 0 ≤ C ∧ 1 ≤ L ∧
    ∀ {t m}, Gaps L t → Stock M t m →
    ∀ᶠ w in atTop,
      ∀ A, Shelf D A →
      ∀ z : Batch P K, z.Cube w → z.Tagged ι A (m 0) →
      ∃ b, b 0 = A ∧ Shapes D t b ∧
      ∀ a, (∀ i ∈ insert 0 t, Hue K (a i)) →
      0 ≤
        d K * z.excess A (m 0) + C * dev w z * energyFee t (amp m) +
        payPairs t (amp m) (preScaled K b a) := by
  obtain ⟨C,T,hc,ht,item⟩ := items coarse
  obtain ⟨R,gear⟩ := gearing K D M hd
  refine ⟨guardFee K C D M,max T R,by cash [d_pos K] unfold [guardFee], by cash,?_⟩
  intro t m g stock
  have all : ∀ᶠ w in atTop, ∀ i ∈ t, ∃ A, ∃ x : Batch P K, CoarseItem ι C w i (m i) A x :=
    (eventually_all_finset t).mpr fun i hi =>
      item i ((le_max_left ..).trans (g.le hi)) _ (stock.high i hi)
  filter_upwards [all, gear (g.mono (le_max_right ..)) stock] with w all gear A shelf z cube tag
  have sel (i) : ∃ B, ∃ x : Batch P K,
      (i = 0 → B = A ∧ x = z) ∧ (i ∈ t → CoarseItem ι C w i (m i) B x) := by
    by_cases hi : i ∈ t
    · obtain ⟨B,x,h⟩ := all i hi
      exact ⟨B,x,fun e => ((g.pos i hi).ne' e).elim, fun _ => h⟩
    · exact ⟨A,z,fun _ => ⟨rfl,rfl⟩, fun h => (hi h).elim⟩
  choose b x low high using sel
  obtain ⟨rfl,rfl⟩ := low 0 rfl
  have sh : Shapes D t b :=
    ⟨fun i hi => (Finset.mem_insert.mp hi).elim (fun e => e ▸ shelf)
      (fun hi => (high i hi).close.shelf (by cash [g.le hi]) hd),
      fun i hi => (high i hi).close⟩
  have ofr : Offered ι (shifted b) m x cut t (rate K (shifted b) m t) w := by
    refine ⟨g.pos,(gear b sh).1,(gear b sh).2,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using cube
      exact (high i hi).cube
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rwa [shifted, shift_zero]
      exact (high i hi).tag
  refine ⟨b,rfl,sh,fun a ha => (ofr.profile a ha).trans (add_le_add
    (tray_price hc (g.mono (by cash)) stock sh high) ?_)⟩
  unfold payPairs
  focus_sum
  rintro ⟨i,j⟩
  unfold preScaled amp
  apply le_of_eq
  field_simp

end OAI.NumberTheory.RankCircuits.DES
