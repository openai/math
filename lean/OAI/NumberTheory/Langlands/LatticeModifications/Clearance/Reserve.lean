module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PanelGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Margin
public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Profile
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Paying out margin reserves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

open Wall

variable {n : ℕ} {α : Type*} {p : ℕ}

/-- A width with room for an arbitrary panel expense up to δ.
Accounts for the amplification at the cut. -/
structure PanelReserve (p : ℕ) (w : Fin n ⊕ α → ℝ) (δ : ℝ) : Prop where
  pos (i) : δ < w i
  mono (i j : Fin n) : i < j → w (.inl i) < w (.inl j) - δ
  ratio (i j) : w (.inl i) < p * (w (.inl j) - δ)

variable {w : Fin n ⊕ α → ℝ} {δ : ℝ}

lemma PanelReserve.spend (h : PanelReserve p w δ) (x) (hx : 0 ≤ x) (hb : ∀ i, x i ≤ δ) :
    InBand p (w - x) where
  pos i := sub_pos.mpr ((hb i).trans_lt (h.pos i))
  mono a b ab := (sub_le_self _ (hx _)).trans_lt
    ((h.mono a b ab).trans_le (sub_le_sub_left (hb _) _))
  ratio i j := (sub_le_self _ (hx _)).trans_lt ((h.ratio i j).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (hb _) _) (Nat.cast_nonneg p)))

lemma PanelReserve.gap (h : PanelReserve p w δ) (hd : 0 ≤ δ) (hp : 0 < p) (i) :
    δ ≤ panelGap p w i := by
  cases i with
  | inr => exact (h.pos _).le
  | inl i =>
    rw [panelGap]
    apply legGap_lower
    · exact fun j hj => (lt_sub_iff_add_lt.mp (h.mono _ _ hj)).le
    · intro j
      have k := h.ratio i j
      rw [mul_sub, lt_sub_iff_add_lt] at k
      have s : (1:ℝ) ≤ p := by exact_mod_cast hp
      exact le_trans (add_le_add le_rfl (le_mul_of_one_le_left hd s)) k.le

lemma PanelReserve.sum {I : Type*} [Fintype I]
    {w : I → Fin n ⊕ α → ℝ} (h : ∀ i, PanelReserve p (w i) δ)
    (x : I → ℝ) (hx : 0 < x) :
    PanelReserve p (∑ i, x i • w i) ((∑ i, x i) * δ) := by
  have mono (a b : I → ℝ) (hab : ∀ i, a i < b i) :
      ∑ i, x i * a i < ∑ i, x i * b i := by
    apply Finset.sum_lt_sum
    · exact fun i _ => mul_le_mul_of_nonneg_left (hab i).le (hx.le i)
    · obtain ⟨i,hi⟩ : ∃ i, 0 < x i := by
        by_contra! hi
        exact hx.not_ge hi
      exact ⟨i,Finset.mem_univ _, mul_lt_mul_of_pos_left (hab i) hi⟩
  constructor
  · simpa [Finset.sum_mul] using fun j => mono _ _ (fun i => (h i).pos j)
  · intro i j hij
    simpa [Finset.sum_mul,mul_sub,Finset.sum_sub_distrib] using
      mono _ _ (fun k => (h k).mono _ _ hij)
  · intro i j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub,mul_left_comm (p:ℝ)]
    exact mono _ _ (fun k => (h k).ratio i j)

variable {Leg E : Type} {A : Arrangement n E Leg} {D : Domain A.clock}

lemma Domain.Buffered.one (hd : D.Buffered δ)
    {t} (ht : t ∈ D.K) (hp : 0 < p) (hs : A.clock.Strict A.order t)
    (hr : A.clock.Spread (Real.log p) t) :
    PanelReserve p (A.clock.span (A.clock.len t) ∘ A.panelEquiv) δ where
  pos i := (hd _ ht _).trans_le (margin_le ..)
  mono i j hij := lt_sub_comm.mp ((hd _ ht _).trans
    (margin_before ((A.order_pairwise _).mp hs.pairwise _ _ hij)))
  ratio i j := by
    have p' : (0:ℝ) < p := Nat.cast_pos.mpr hp
    rw [mul_sub]
    exact lt_sub_comm.mp ((mul_lt_mul_of_pos_left (hd _ ht _) p').trans
      (margin_ratio p' hr (A.legEquiv i) (A.legEquiv j)))

lemma Domain.Buffered.colors {I : Type*} [Fintype I] (hd : D.Buffered δ)
    {cols : I → A.clock.Color} (ht : ∀ i, cols i ∈ D.K)
    (hp : 0 < p) (hs : ∀ i, A.clock.Strict A.order (cols i))
    (hr : ∀ i, A.clock.Spread (Real.log p) (cols i))
    {x : I → ℝ} (hx : 0 < x) :
    PanelReserve p (A.clock.span (A.clock.polar cols x) ∘ A.panelEquiv) ((∑ i, x i)*δ) := by
  convert PanelReserve.sum (fun i => hd.one (ht i) hp (hs i) (hr i)) x hx using 1
  rw [ClockData.polar_eq_sum]
  ext
  simp

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
