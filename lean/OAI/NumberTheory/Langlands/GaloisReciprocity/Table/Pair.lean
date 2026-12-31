module

public import OAI.NumberTheory.Langlands.RankHom
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Event
import Mathlib.Tactic.Linarith

/-!
# Pairs with a projection property

Think two embeddings (`lo`, `hi`) of the same cuts into a joint
lattice. We optimize over cuts at `hi` against a test cut at `lo`.
`Optimal`: this optimization can be done using horizontal cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

/-- A pair of embeddings. -/
structure Pair (L W : Type) [CompleteLattice L] [Ranked L] [CompleteLattice W] [Ranked W] where
  lo : BoundedLatticeHom L W
  hi : BoundedLatticeHom L W
  rank_lo : ∀ x, rk (lo x) = rk x
  rank_hi : ∀ x, rk (hi x) = rk x

namespace Pair

variable {L W : Type} [CompleteLattice L] [Ranked L] [CompleteLattice W] [Ranked W]

variable (p : Pair L W) (x : L)

/-- Horizontal cut: same both sides. -/
def Flat : Prop := p.lo x = p.hi x

/-- Gain against `x`. -/
def gain (s : ℝ) (y : L) : ℝ := rk (p.lo x ⊓ p.hi y) - s * rk y

def Wins (s : ℝ) (y : L) : Prop := ∀ z, p.gain x s z ≤ p.gain x s y

def Optimal : Prop := ∀ a t, ∃ y, p.Flat y ∧ p.Wins a t y

variable {x} {y z : L} {s t : ℝ}

def loHom : RankHom L W :=
  ⟨p.lo, 1, zero_le_one, fun x => (p.rank_lo x).trans (one_mul _).symm⟩

lemma lo_mono : Monotone p.lo := p.loHom.monotone

lemma lo_le : p.lo x ≤ p.lo y ↔ x ≤ y :=
  p.loHom.le_iff_le zero_lt_one _ _

lemma lo_inj : Function.Injective p.lo :=
  p.loHom.injective zero_lt_one

def hiHom : RankHom L W :=
  ⟨p.hi, 1, zero_le_one, fun x => (p.rank_hi x).trans (one_mul _).symm⟩

lemma hi_mono : Monotone p.hi := p.hiHom.monotone

lemma hi_le : p.hi x ≤ p.hi y ↔ x ≤ y :=
  p.hiHom.le_iff_le zero_lt_one _ _

lemma hi_inj : Function.Injective p.hi :=
  p.hiHom.injective zero_lt_one

lemma flat_bot : p.Flat ⊥ := by rw [Flat, map_bot, map_bot]
lemma flat_top : p.Flat ⊤ := by rw [Flat, map_top, map_top]

variable {p}

lemma Flat.sup (h : p.Flat x) (k : p.Flat y) : p.Flat (x ⊔ y) := by
  rw [Flat, map_sup, map_sup, h, k]

lemma Flat.inf (h : p.Flat x) (k : p.Flat y) : p.Flat (x ⊓ y) := by
  rw [Flat, map_inf, map_inf, h, k]

lemma Flat.inter (h : p.Flat y) (x) : rk (p.lo x ⊓ p.hi y) = rk (x ⊓ y) := by
  rw [← h, ← map_inf, rank_lo]

lemma gain_sup_inf (p : Pair L W) (x : L) (s : ℝ) (y z : L) :
    p.gain x s y + p.gain x s z ≤ p.gain x s (y ⊔ z) + p.gain x s (y ⊓ z) := by
  have h := gap_sup_add_gap_inf (p.lo x) (p.lo x) (p.hi y) (p.hi z)
  rw [sup_idem, inf_idem, ← map_sup, ← map_inf] at h
  unfold gap at h
  unfold gain
  linarith only [h, congrArg (s * ·) (rk_sup_add_rk_inf y z)]

lemma gain_sub (p : Pair L W) (x y : L) (s t : ℝ) :
    p.gain x t y = p.gain x s y - (t - s) * rk y := by
  unfold gain
  ring

lemma Wins.cross (hy : p.Wins x s y) (hz : p.Wins x t z) (h : s < t) : z ≤ y := by
  have h₀ : p.gain x s z ≤ p.gain x s (y ⊓ z) := by
    linarith only [p.gain_sup_inf x s y z, hy (y ⊔ z)]
  have h₁ := hz (y ⊓ z)
  rw [gain_sub _ _ _ s, gain_sub _ _ z s] at h₁
  have h₂ : (t - s) * rk z ≤ (t - s) * rk (y ⊓ z) := by linarith only [h₀, h₁]
  exact inf_eq_right.mp (eq_of_le_of_rk_ge inf_le_right
    ((mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp h₂))

lemma gain_mono (p : Pair L W) (x : L) (h : s ≤ 0) : Monotone (p.gain x s) :=
  fun _ _ k => sub_le_sub (rk_mono (inf_le_inf le_rfl (p.hi_mono k)))
    (mul_le_mul_of_nonpos_left (rk_mono k) h)

lemma gain_one (p : Pair L W) (x y : L) : p.gain x 1 y = -gap (p.hi y) (p.lo x) := by
  rw [gain, one_mul, gap, rank_hi, inf_comm, neg_sub]

lemma gain_anti (p : Pair L W) (x : L) (h : 1 ≤ s) : Antitone (p.gain x s) := by
  intro a b k
  rw [gain_sub _ _ _ 1, gain_sub _ _ a 1, gain_one, gain_one]
  exact sub_le_sub (neg_le_neg (gap_mono_left (p.hi_mono k) _))
    (mul_le_mul_of_nonneg_left (rk_mono k) (sub_nonneg.mpr h))

lemma wins_zero : p.Wins x 0 y ↔ p.lo x ≤ p.hi y := by
  unfold Wins
  simp only [gain, zero_mul, sub_zero]
  constructor
  · intro h
    specialize h ⊤
    rw [map_top, inf_top_eq] at h
    exact inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left h)
  · intro h z
    rw [inf_eq_left.mpr h]
    exact rk_mono inf_le_left

lemma wins_one : p.Wins x 1 y ↔ p.hi y ≤ p.lo x := by
  simp only [Wins, gain_one, neg_le_neg_iff]
  constructor
  · intro h
    specialize h ⊥
    rw [map_bot, gap_eq_zero.mpr bot_le, gap_nonpos] at h
    exact h
  · intro h z
    rw [gap_eq_zero.mpr h]
    exact gap_nonneg _ _

/-- Optimization also in any horizontal interval. -/
lemma Optimal.interval (h : p.Optimal) {a b : L}
    (ha : p.Flat a) (hb : p.Flat b) (hab : a ≤ b) (x : L) (s : ℝ) :
    ∃ y ∈ Set.Icc a b, p.Flat y ∧
      ∀ z ∈ Set.Icc a b, p.gain x s z ≤ p.gain x s y := by
  rcases le_or_gt s 0 with hs | hs
  · exact ⟨b, ⟨hab, le_rfl⟩, hb, fun _ hz => p.gain_mono x hs hz.2⟩
  rcases le_or_gt 1 s with hs' | hs'
  · exact ⟨a, ⟨le_rfl, hab⟩, ha, fun _ hz => p.gain_anti x hs' hz.1⟩
  -- Clamp the target to the interval.
  let x' := a ⊔ (b ⊓ x)
  obtain ⟨y, hy, hy'⟩ := h x' s
  have hm : y ∈ Set.Icc a b := by
    have ha' : p.hi a ≤ p.lo x' := by rw [← ha]; exact p.lo_mono le_sup_left
    have hb' : p.lo x' ≤ p.hi b := by rw [← hb]; exact p.lo_mono (sup_le hab inf_le_left)
    exact ⟨hy'.cross (wins_one.mpr ha') hs', (wins_zero.mpr hb').cross hy' hs⟩
  refine ⟨y, hm, hy, ?_⟩

  have offset (z : L) (hz : z ∈ Set.Icc a b) :
      p.gain x' s z = p.gain x s z + gap (p.hi a) (p.lo x) := by
    have h₁ : p.lo b ⊓ p.lo x ⊓ p.hi z = p.lo x ⊓ p.hi z := by
      rw [hb, inf_assoc]
      exact inf_eq_right.mpr (inf_le_right.trans (p.hi_mono hz.2))
    have h₂ : p.hi a ⊓ (p.lo x ⊓ p.hi z) = p.hi a ⊓ p.lo x := by
      rw [← inf_assoc]
      exact inf_eq_left.mpr (inf_le_left.trans (p.hi_mono hz.1))
    have h₃ := rk_sup_add_rk_inf (p.hi a) (p.lo x ⊓ p.hi z)
    rw [h₂] at h₃
    unfold x' gain gap
    rw [map_sup, map_inf, ha, sup_inf_assoc_of_le _ (p.hi_mono hz.1), h₁]
    linarith only [h₃]
  intro z hz
  have := hy' z
  rwa [offset _ hz, offset _ hm, add_le_add_iff_right] at this

end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
