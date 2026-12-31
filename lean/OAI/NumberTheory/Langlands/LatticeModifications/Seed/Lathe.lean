module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Recital
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Gingham

/-!
# Seed slope and depth grids

P4. Each packet will be indexed by a worker charge slope k.
Choose its product-of-switches sample stencil near depths `focus k`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed
open Pin

structure Lathe {Leg : Type} [Fintype Leg]
    (c : ClockData Leg) (x : Chip) (m : Micro) where
  t : c.Color
  ht : ∀ i, m.Wrap (clock c t i)
  v : c.Osc → ℝ
  hv : ∀ i, m.Wrap (v i)
  o : Organ x m
  card : (Fintype.card c.Osc : ℝ) ≤ m.shoe
  a : ℝ
  b : ℝ
  top : ℝ
  ha : m.Wrap a
  hb : m.Wrap (b-a)
  high : b ≤ top
  bound : m.Wrap top

namespace Lathe

/-- Price padding. -/
def pad (m : Micro) := m.lg ^ (-40000:ℝ)

/-- Coupon increment. -/
def jump (m : Micro) := m.lg ^ (-30000:ℝ)

lemma pad_pos (m) : 0 < pad m := by unfold pad; positivity
lemma jump_pos (m) : 0 < jump m := by unfold jump; positivity

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {x : Chip} {m : Micro} (L : Lathe c x m)
  {j k : c.Osc → ℝ}

abbrev field := simplex L.v L.a

abbrev d := L.o.slope c L.t

def pace (i : c.Osc) := (1 + notch m)*L.d i

def focus (k : c.Osc → ℝ) (i) :=
  L.v i + notch m * (m.lg^(0.1:ℝ) - k i)

/-- Reserve price at this slope. -/
def ask (k : c.Osc → ℝ) :=
  (L.a + L.b)/2 - notch m/2 * ∑ i, (k i + L.d i/2)^2

include L
lemma hm : m.Giant := L.o.hm
lemma ab : L.a < L.b := sub_pos.mp L.hb.pos
lemma vp (i) : 0 < L.v i := (L.hv i).pos

lemma d_pos (i) : 0 < L.d i := mul_pos L.o.scale_pos (L.ht i).pos

lemma d_bounds (i) : m.lg^(-7003:ℝ) ≤ L.d i ∧ L.d i ≤ m.lg^(-6997:ℝ) := by
  constructor <;> growth unfold [d,Organ.slope] [L.hm,L.o.scale_bounds,L.ht i]

lemma pace_pos (i) : 0 < L.pace i :=
  mul_pos (add_pos one_pos (notch_pos m)) (L.d_pos i)

lemma pace_le (i) : L.pace i ≤ 1 := by
  growth unfold [pace,notch] [L.hm,L.d_bounds i]

lemma grid {b} (hb : b ≤ L.a) : Nonempty (Gingham L.v L.a b L.pace) :=
  gingham L.vp hb L.pace_pos

lemma k_bound (h : k ∈ L.field) (i) : 0 ≤ k i ∧ k i ≤ m.lg^(0.01:ℝ) := by
  refine ⟨h.1 i, (coord_lt_of_mem_simplex L.vp h i).le.trans ?_⟩
  growth [L.hm,L.ha,L.hv i]

lemma focus_lo (h : k ∈ L.field) (i) : L.v i ≤ L.focus k i := by
  apply le_add_of_nonneg_right (mul_nonneg (notch_pos m).le (sub_nonneg.mpr _))
  growth [L.hm,L.k_bound h i]

lemma focus_hi (h : k ∈ L.field) (i) :
    L.focus k i ≤ L.v i + m.lg^(-0.8:ℝ) := by
  apply add_le_add_right
  growth unfold [notch] [L.hm,L.k_bound h i]

lemma focus_nonneg (h : k ∈ L.field) : 0 ≤ L.focus k :=
  fun i => (L.vp i).le.trans (L.focus_lo h i)

lemma ask_le (k : c.Osc → ℝ) : L.ask k + jump m ≤ L.b := by
  have t : jump m ≤ (L.b-L.a)/2 := by growth unfold [jump] [L.hm,L.hb]
  have : L.ask k ≤ _ := sub_le_self _ (mul_nonneg (half_pos (notch_pos m)).le
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith

lemma jump_le : jump m ≤ L.top := by growth unfold [jump] [L.hm,L.bound]

private lemma ask_lo (h : k ∈ L.field) : L.a+(L.b-L.a)/3 ≤ L.ask k := by
  have pen : notch m/2 * ∑ i, (k i + L.d i/2)^2 ≤ (L.b-L.a)/6 := by
    have bound (i) : (k i + L.d i/2)^2 ≤ m.lg^(0.1:ℝ) := by
      growth [L.hm,L.k_bound h i,L.d_bounds i]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => bound i)
      (half_pos (notch_pos m)).le) ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    growth unfold [notch] [L.hm,L.hb,L.card]
  unfold ask; linarith

lemma score_le (hk : k ∈ L.field)
    {p r s : c.Osc → ℝ} (hp : p ∈ Set.Icc 0 k)
    {z : ℝ} (hz : 0 ≤ z) (dr : ∀ i, s i ≤ r i + z) :
    p ⬝ᵥ s ≤ p ⬝ᵥ r + m.lg^(0.02:ℝ)*z := by
  rw [← sub_le_iff_le_add', ← dotProduct_sub]
  have bd i : p i * (s-r) i ≤ m.lg^(0.01:ℝ)*z := by
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (dr i)) (hp.1 i)).trans
      (mul_le_mul_of_nonneg_right ((hp.2 i).trans (L.k_bound hk i).2) hz)
  unfold dotProduct
  refine (Finset.sum_le_sum fun i _ => bd i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hz
  growth [L.hm,L.card]

lemma offset (hk : k ∈ L.field) :
    (L.b-L.a)/4 ≤ L.ask k - k ⬝ᵥ L.focus k := by
  have s := L.score_le hk ⟨hk.1,le_rfl⟩ (by positivity) (L.focus_hi hk)
  have a := hk.2
  rw [dotProduct_comm] at a
  have t : m.lg^(0.02:ℝ) * m.lg^(-0.8:ℝ) ≤ (L.b-L.a)/12 := by
    growth [L.hm,L.hb]
  linarith [L.ask_lo hk]

/-- Interaction algebra on one axis. -/
private lemma shake (k j : c.Osc → ℝ) (i) :
    notch m/2*((j i + L.d i/2)^2 - (k i + L.d i/2)^2)
      + k i * (L.focus j i - L.focus k i)
      + L.d i * min (L.focus j i - L.focus k i) 0 =
    notch m/2 * |j i-k i| * (|j i-k i| - L.d i) := by
  rw [show L.focus j i - L.focus k i = -(notch m * (j i-k i)) by unfold focus; ring]
  rcases le_total 0 (j i-k i) with e|e
  · rw [min_eq_left (neg_nonpos.mpr (mul_nonneg (notch_pos m).le e)),abs_of_nonneg e]
    ring
  · rw [min_eq_right (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (notch_pos m).le e)),abs_of_nonpos e]
    ring

/-- The tile can separate distinct slope groups, with room for the
coupon increment. -/
lemma sword (ne : j ≠ k)
    (sep : ∀ i, j i ≠ k i → L.pace i ≤ |j i - k i|) :
    jump m ≤ L.ask k - L.ask j + (k ⬝ᵥ L.focus j - k ⬝ᵥ L.focus k)
      + hinge L.d (L.focus k) (L.focus j) := by
  unfold hinge ask
  rw [sub_sub_sub_cancel_left, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← dotProduct_sub]
  unfold dotProduct
  simp only [← Finset.sum_add_distrib, Pi.sub_apply,L.shake]
  have hit (i) (e : j i ≠ k i) : jump m ≤
      notch m/2 * |j i-k i| * (|j i-k i| - L.d i) := by
    have p := sep i e
    rw [pace,add_mul,one_mul] at p
    have hd := L.d_pos i
    have hn := notch_pos m
    apply le_trans (b := notch m/2 * L.d i * (notch m * L.d i))
    · growth unfold [notch,jump] [L.hm,L.d_bounds i]
    · gcongr
      · exact le_trans (le_add_of_nonneg_right (by positivity)) p
      · linarith
  obtain ⟨i,e⟩ : ∃ i, j i ≠ k i := not_forall.mp (ne ∘ funext)
  refine (hit i e).trans (Finset.single_le_sum
    (f := fun i => notch m/2 * |j i-k i| * (|j i-k i| - L.d i)) ?_ (Finset.mem_univ i))
  intro z _
  by_cases h : j z = k z
  · simp [h]
  · exact (jump_pos m).le.trans (hit z h)

end Lathe
end OAI.NumberTheory.Langlands.LatticeModifications.Seed
