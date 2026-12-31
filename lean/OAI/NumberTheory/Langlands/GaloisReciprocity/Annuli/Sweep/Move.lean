module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.Mesh

/-!
Affine schedules during a player move.

φ records deviations in contacts of the mobile player with peers (0 on all other
slots); everything else held fixed. Rates adjust to keep row totals equal to price;
a portion of price is allocated to the contacts and the rest to the rate diagonal
(instead of the diagonal entry of the contact matrix). Cash adjusts the allowance
to price in the penalty changes (and possible mismatch expense) at both kinds of
boundary.

* Exit: contacts with peers dropped to finish depth.
* Spike: one contact with a peer hits its merger threshold. Both players then have
  rate exactly this threshold; positive cash.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {I : Type} [Fintype I] [Nonempty I]

variable {R : Campaign p K I} {k : I}

structure Move (R : Campaign p K I) where
  b : Board K I
  j : ℕ
  l : ℝ
  t : ℝ
  i : I
  a : Turn R b j l t i
  w : ℝ
  next : Next R b j l t w

namespace Move

open ArithmeticGeometry.Langlands

variable (M : Move R)

/-- Weighted deviation. -/
def extra (φ : I → ℝ) :=
  ∑ k ∈ M.b.s.erase M.i, φ k * M.b.m k

def rate (φ : I → ℝ) (k : I) :=
  R.rate M.b M.j k -
    (if k = M.i then M.extra φ else φ k * M.b.m M.i) / M.b.m k

def pos (y : K) (k : I) : K := if k = M.i then y else M.b.x k

def cost (φ : I → ℝ) (y : K) :=
  R.F M.j (orders M.b.s (M.pos y) (M.rate φ))

def W := R.weight (M.b.load M.i)

/-- Harmonic financing of merger overruns, linear in deviations `φ`. -/
def cash (φ : I → ℝ) :=
  M.W * M.b.m M.i ^ 3 * (14 * M.extra φ / R.g)

def Good (φ : I → ℝ) (y : K) : Prop :=
  (∀ k ∈ M.b.s, M.rate φ k ∈ Set.Ioo R.h R.h⁻¹) ∧
    M.cost φ y ≤ M.w + R.penalty M.b + M.cash φ

def peers := M.b.peers M.i M.t

/-- Hole threshold. -/
def D (k : I) :=
  M.t + (R.P.price M.j - M.b.load M.i) / (M.b.m M.i + M.b.m k)

def exit (k : I) : ℝ := if k ∈ M.peers then M.l - M.t else 0

def spike (k d : I) : ℝ := if d = k then M.D k - M.t else 0

/-- Fresh point at finish. -/
def Fresh (y : K) : Prop :=
  Depth p (y - M.b.x M.i) M.l ∧
    ∀ k ∈ M.b.s, k ≠ M.i → Depth p (y - M.b.x k) (min M.l (M.b.d M.i k))

/-- Merger voucher supplied at a hole. -/
def Ticket (k : I) (y : K) : Prop :=
  BLine.pt y ∈ R.P.dom ∧
    (R.P.start ≤ M.D k → M.D k ∈ rates R.h →
      ∀ S : Finset (K × ℝ), ↑S ⊆ R.P.allows R.h → (M.b.x k, M.D k) ∈ S →
        R.F M.j (insert (y, M.D k) S) = R.F M.j S)

lemma Wnn : 0 ≤ M.W := R.weight_nonneg _

lemma back (h : M.Good (fun _ => 0) (M.b.x M.i)) : R.Bound M.b M.j M.w := by
  have ep : M.pos (M.b.x M.i) = M.b.x := by
    ext k
    rw [pos]
    split
    · subst k; rfl
    · rfl
  have ex : M.extra (fun _ => 0) = 0 := by simp [extra]
  have er : M.rate (fun _ => 0) = R.rate M.b M.j := by
    ext k
    simp [rate, ex]
  have := h.2
  rwa [cost, cash, ep, er, ex, mul_zero, zero_div, mul_zero, add_zero] at this

lemma exit_le (k : I) : M.exit k ≤ 0 := by
  rw [exit]
  split
  · exact sub_nonpos.mpr M.a.ordered
  · exact le_rfl

lemma exit_ge (k : I) : M.l - M.t ≤ M.exit k := by
  rw [exit]
  split
  · exact le_rfl
  · exact sub_nonpos.mpr M.a.ordered

lemma exit_d (hk : k ∈ M.b.s) (hki : k ≠ M.i) :
    min M.l (M.b.d M.i k) = M.b.d M.i k + M.exit k := by
  rw [exit]
  split
  next h =>
    rw [(peer h).2.2, min_eq_left M.a.ordered, add_sub_cancel]
  next h => rw [min_eq_right (M.a.other hk hki h), add_zero]

lemma exit_extra : M.extra M.exit ≤ 0 :=
  sum_nonpos fun k hk => mul_nonpos_of_nonpos_of_nonneg (M.exit_le k)
    (M.a.pos (mem_of_mem_erase hk)).le

lemma total_pos (hk : k ∈ M.peers) : 0 < M.b.m M.i + M.b.m k :=
  add_pos (M.a.pos M.a.live) (M.a.pos (peer hk).1)

lemma D_mul (hk : k ∈ M.peers) :
    (M.D k - M.t) * (M.b.m M.i + M.b.m k) = R.P.price M.j - M.b.load M.i := by
  rw [D, add_sub_cancel_left, div_mul_cancel₀ _ (M.total_pos hk).ne']

lemma D_gt (hk : k ∈ M.peers) : M.t < M.D k :=
  lt_add_of_pos_right _ (div_pos (R.gpos.trans_le (M.a.surplus M.a.live)) (M.total_pos hk))

lemma D_rat (hk : k ∈ M.peers) : RatDepth (M.D k) :=
  M.a.rat_t.add (((R.sound.price_rat _ M.a.top).sub M.a.load_rat).div
    ((M.a.rational M.a.live).add (M.a.rational (peer hk).1)))

lemma D_gap (hk : k ∈ M.peers) :
    R.g ≤ (M.D k - M.t) * (2 * M.b.m M.i) := by
  refine (M.a.surplus M.a.live).trans ?_
  rw [← M.D_mul hk, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (M.a.lighter hk))
    (sub_nonneg.mpr (M.D_gt hk).le)

lemma extra_spike (hk : k ∈ M.peers) :
    M.extra (M.spike k) = (M.D k - M.t) * M.b.m k := by
  rw [extra, sum_eq_single_of_mem k
    (mem_erase.mpr ⟨(peer hk).2.1, (peer hk).1⟩), spike, ite_eq_left rfl]
  intro d _ hd
  rw [spike, ite_eq_right hd, zero_mul]

lemma rate_spike_i (hk : k ∈ M.peers) : M.rate (M.spike k) M.i = M.D k := by
  rw [rate, Campaign.rate, M.a.waiting, ite_eq_left rfl, M.extra_spike hk,
    ← M.D_mul hk, mul_add, add_div, mul_div_cancel_right₀ _ (M.a.pos M.a.live).ne']
  ring

lemma rate_spike_k (hk : k ∈ M.peers) : M.rate (M.spike k) k = M.D k := by
  rw [rate, Campaign.rate, M.a.at_peer hk, M.a.load_peer hk, ite_eq_right (peer hk).2.1,
    spike, ite_eq_left rfl, ← M.D_mul hk, mul_add, add_div,
    mul_div_cancel_right₀ _ (M.a.pos (peer hk).1).ne']
  ring

def chip (k : I) : ℝ := M.W * M.b.m M.i ^ 2 * M.b.m k

lemma chip_nn (hk : k ∈ M.peers) : 0 ≤ M.chip k :=
  mul_nonneg (mul_nonneg M.Wnn (sq_nonneg _)) (M.a.pos (peer hk).1).le

lemma cash_spike (hk : k ∈ M.peers) :
    7 * M.chip k ≤ M.cash (M.spike k) := by
  rw [cash, M.extra_spike hk, ← mul_div_assoc, le_div_iff₀ R.gpos]
  refine (mul_le_mul_of_nonneg_left (M.D_gap hk)
    (mul_nonneg (by norm_num) (M.chip_nn hk))).trans ?_
  rw [chip]
  exact le_of_eq (by ring)

/-- Needed cable maximum principle. -/
def Principle : Prop :=
  (∀ y, M.Fresh y → M.Good M.exit y) →
    (∀ k ∈ M.peers, ∀ y, M.Ticket k y → M.Good (M.spike k) y) →
      M.Good (fun _ => 0) (M.b.x M.i)

end Move

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep
