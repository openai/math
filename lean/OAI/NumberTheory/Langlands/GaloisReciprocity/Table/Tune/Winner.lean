module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Product
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Contest

/-!
# Select a winner
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter _root_.Topology

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R}
  (a : Tune Q)

variable [Finite R]

abbrev rowIndex (Q : Quest t R) : Fintype Q.Row := Fintype.ofFinite _

attribute [local instance] rowIndex

/-- Optimal pair. -/
def primePair (i) := (a.sat i).optimal.choose

lemma optimal (i) : (a.primePair i).Optimal := (a.sat i).optimal.choose_spec

def slow (i) := gap (a.start i) (a.pass i 0) / rk (a.start i)

def δ (i) :=
  2*√(a.slow i) + 2*(Q.b+1)*price (a.T - a.N * a.c.cost) (a.c.q i)

lemma δp (i) : 0 < a.δ i := by
  unfold δ
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by positivity) (price_pos ..))

lemma δt : Tendsto a.δ late (𝓝 0) := by
  have h : Tendsto a.slow late (𝓝 0) := a.start_leak
  simpa using! (h.sqrt.const_mul 2).add
    ((price_decay a.c.tend (sub_pos.mpr a.tcost)).const_mul (2*(Q.b+1) : ℝ))

def prize (i) := winnings (a.primePair i) (a.pass i) (a.totalPass i) (a.δ i)

lemma winner_exists (i) :
    ∃ v, (a.d i).Horiz v ∧ ∀ y, a.prize i y ≤ a.prize i v :=
  won _ _ (a.optimal i) (a.δp i)

def winner (i) := (a.winner_exists i).choose

def mass (i) := rk (a.winner i)

lemma winner_flat (i) : (a.d i).Horiz (a.winner i) := (a.winner_exists i).choose_spec.1

lemma won_prize (i) (y) : a.prize i y ≤ a.prize i (a.winner i) :=
  (a.winner_exists i).choose_spec.2 _

lemma start_small (i) (p : 0 < rk (a.start i)) :
    gap (a.start i) (a.pass i 0) ≤ (a.δ i)^2/4 * rk (a.start i) := by
  rw [← div_le_iff₀ p]
  change a.slow i ≤ _
  have s : 0 ≤ a.slow i := div_nonneg (gap_nonneg ..) p.le
  have b : 2*√(a.slow i) ≤ a.δ i :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (price_pos ..).le)
  linarith [pow_le_pow_left₀ (by positivity) b 2, Real.sq_sqrt s]

lemma start_prize : ∀ᶠ i in late,
    (Q.b+1) * price a.T (a.c.q i) ≤ a.prize i (a.winner i) := by
  filter_upwards [a.start_mass,a.δt.eventually (ge_mem_nhds zero_lt_one)] with i h hd
  refine le_trans ?_ (a.won_prize i (a.start i))
  refine le_trans ?_ (w_lower _ _ _ (a.δp i) hd (a.start_flat i) 0
    (le_iSup ..) (a.start_small _ ((price_pos ..).trans_le h)))
  have b : _ ≤ a.δ i := le_add_of_nonneg_left (by positivity)
  have f := mul_le_mul b h (price_pos ..).le (a.δp i).le
  rw [mul_assoc, ← price_add, sub_add_cancel] at f
  linarith

lemma winner_stats : ∀ᶠ i in late,
    price a.T (a.c.q i) ≤ a.mass i ∧
    gap (a.winner i) (a.totalPass i) ≤ a.δ i * ((Q.b+1) * a.mass i) ∧
    (1-2*a.δ i) * a.mass i ≤ ∑ᶠ v, rk (a.pass i v ⊓ a.winner i) := by
  filter_upwards [a.start_prize,a.δt.eventually (ge_mem_nhds zero_lt_one)] with i p hd
  have b : 0 < (Q.b:ℝ) + 1 := by positivity
  have n := (mul_pos b (price_pos ..)).trans_le p
  obtain ⟨m,g,w⟩ := w_upper _ _ _ (a.δp i) hd (a.winner_flat i) n.le
  rw [finsum_eq_sum_of_fintype]
  exact ⟨(mul_le_mul_iff_right₀ b).mp (p.trans m),g,w⟩

lemma mass_pos : ∀ᶠ i in late, 0 < a.mass i :=
  a.winner_stats.mono (fun _ h => (price_pos ..).trans_le h.1)

/-- The selected zoom. -/
def zoom : Zoom :=
  ⟨fun i => (a.mass i)⁻¹, a.mass_pos.mono fun _ h => (inv_pos.mpr h).le⟩

lemma zoom_mass : ∀ᶠ i in late, a.zoom.m i * a.mass i = 1 :=
  a.mass_pos.mono fun _ h => inv_mul_cancel₀ h.ne'

lemma zoom_leak : a.zoom.Null (fun i => gap (a.winner i) (a.totalPass i)) := by
  have b : Tendsto (fun i => a.δ i * (Q.b+1)) late (𝓝 0) := by
    simpa using a.δt.mul_const (Q.b+1 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
  · exact a.zoom.mn.mono fun _ h => mul_nonneg h (gap_nonneg ..)
  filter_upwards [a.winner_stats,a.mass_pos] with i h p
  change (a.mass i)⁻¹ * _ ≤ _
  rw [inv_mul_le_iff₀ p,mul_comm (a.mass i),mul_assoc]
  exact h.2.1

lemma zoom_price {s} (hs : a.T < s) :
    a.zoom.Null (fun i => price s (a.c.q i)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (price_decay a.c.tend (sub_pos.mpr hs))
  · exact a.zoom.mn.mono fun _ h => mul_nonneg h (price_pos ..).le
  filter_upwards [a.winner_stats] with i h
  rw [← price_ratio]
  change (a.mass i)⁻¹ * _ ≤ _
  rw [← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (price_pos ..).le (price_pos ..) h.1

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
