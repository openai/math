module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Grid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Act
public import OAI.NumberTheory.Langlands.FinLaw.Map
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Uniform sampler geometry

Partition a high panel into time cells, N groups of S cells each. Sampler
uses restrictions of the high panel input, one cell uniformly chosen per group.
The activating mass is as small as prescribed by choice of S, independently
of cell size (controlled for sampling concentration by choice of N).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

/-- The data of the grid. -/
structure Canvas (g : Geo) (H : Box) where
  n : ℕ
  k : ℕ
  n_pos : 0 < n
  k_pos : 0 < k
  cut : Finset ℝ
  cell : Fin n × Fin k → Shape g.K
  grid : Grid H cut cell

namespace Canvas

variable {g : Geo} {H : Box} (c : Canvas g H) {A : Alphabet}

lemma exists_canvas (g H) (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    ∃ c : Canvas g H, c.n = n ∧ c.k = k ∧ c.cut.card ≤ n * k + 1 := by
  have : Nonempty (Fin n × Fin k) := ⟨⟨⟨0,hn⟩, ⟨0,hk⟩⟩⟩
  obtain ⟨cut, cell, hc, hg⟩ := Grid.exists_grid g.K H (Fin n × Fin k)
  exact ⟨⟨n, k, hn, hk, cut, cell, hg⟩, rfl, rfl, by simpa using hc⟩

lemma n_pos' : 0 < (c.n : ℝ) := Nat.cast_pos.mpr c.n_pos
lemma k_pos' : 0 < (c.k : ℝ) := Nat.cast_pos.mpr c.k_pos

/-- Activating mass. -/
def μ : ℝ := H.moment / c.k

lemma μ_pos : 0 < c.μ := div_pos H.moment_pos c.k_pos'

lemma mass (i) : (c.cell i).mass = c.μ / c.n := by
  rw [c.grid.mass, μ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Nat.cast_mul, mul_comm, div_div]

lemma sum_otherMass : ∑ i, (c.cell i).otherMass = H.mass := by
  have eq : (box g.K .high H).thick = ∑ i, (c.cell i).thick := by
    ext z
    rw [Profile.sum_apply]
    exact c.grid.cover z
  rw [← box_high_otherMass g.K H]
  simp only [Shape.otherMass, c.grid.partition.side, box_side,
    Side.flip_high, Side.mass_low, eq, Profile.mass_sum]

/-- Conditions for sampling and activation, independent of input. -/
structure Fit (s : Scale) (δ : ℝ) : Prop where
  high : s.High H
  limit : (c.cut.card : ℝ) ≤ Real.exp (s.M ^ 110)
  reg (i) : (c.cell i).Regular
  lo : s.c / 2 ≤ c.μ
  hi : c.μ ≤ s.c
  pos : 0 < δ
  lt : δ < 1
  small : 1 / (c.n : ℝ) ≤ δ^4

abbrev proj (i) := g.F.proj c.grid.partition i

def law : FinLaw (Fin c.k) :=
  have : Nonempty (Fin c.k) := ⟨⟨0, c.k_pos⟩⟩
  FinLaw.unif _

lemma sum_expect (f : Fin c.n × Fin c.k → ℝ) :
    ∑ i, c.law.expect (fun a => f (i,a)) = (∑ j, f j) / c.k := by
  simp only [law, FinLaw.expect_unif, ← Finset.mul_sum]
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.sum_prod_type, div_eq_inv_mul]

variable (R : ℝ) (Y : (g.F.slot (g.box .high H)).Flag A)

def toll (i) := (g.F.fee (c.cell i)).toll R ((c.proj i).flag Y)

def plan : g.F.Plan A where
  side := .high
  M := R
  ι := Fin c.n
  m _ := c.μ / c.n
  Ω _ := Fin c.k
  law _ := c.law
  cell i a := c.cell (i,a)
  input i a := (c.proj (i,a)).flag Y
  rent i a := (c.toll R Y (i,a)).toReal / (2*R)

lemma plan_c : (c.plan R Y).c = c.μ := by
  change (∑ _ : Fin c.n, c.μ / c.n) = _
  simp [mul_div_cancel₀ _ c.n_pos'.ne']

lemma plan_d : (c.plan R Y).d = H.mass / c.k := by
  rw [← c.sum_otherMass]
  exact c.sum_expect (fun i => (c.cell i).otherMass)

lemma budget_formula : (c.plan R Y).budget =
    (∑ i, (c.toll R Y i).toReal) / (2*R) / c.k + 2 * c.μ * (H.mass / c.k) := by
  rw [Surface.Plan.budget, plan_c, plan_d, Finset.sum_div]
  congr 1
  exact c.sum_expect (fun i => (c.toll R Y i).toReal / (2*R))

/-- Fit and input budget. -/
structure Ready (s : Scale) (δ : ℝ) : Prop extends c.Fit s δ where
  radius : 0 < R
  range : Y.InRange (-R) R
  toll_nonneg (i) : 0 ≤ c.toll R Y i
  sum_le : (∑ i, c.toll R Y i) ≤ ↑(2*R * ((R-3)*H.moment) : ℝ)
  gap : δ * R ≤ 1

private lemma coe_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (↑(∑ i ∈ s, f i) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on <;> simp_all

namespace Ready

open ArithmeticIntersections

variable {c R Y} {s : Scale} {δ : ℝ} (h : c.Ready R Y s δ)
include h

lemma toll_cast (i) : ((c.toll R Y i).toReal : EReal) = c.toll R Y i := by
  have : c.toll R Y i ≤ ∑ j, c.toll R Y j :=
    Finset.single_le_sum (fun j _ => h.toll_nonneg j) (Finset.mem_univ i)
  exact EReal.coe_toReal
    ((this.trans h.sum_le).trans_lt (EReal.coe_lt_top _)).ne
    ((show (⊥ : EReal) < 0 by simp).trans_le (h.toll_nonneg i)).ne'

lemma valid : (c.plan R Y).Valid δ where
  pos := h.pos
  lt := h.lt
  radius := h.radius
  mass_pos := c.plan_c R Y ▸ c.μ_pos
  small i := by
    rw [plan_c]
    change c.μ / c.n ≤ _
    rw [← one_div_mul_eq_div]
    exact mul_le_mul_of_nonneg_right h.small c.μ_pos.le
  side i a := (c.grid.block (i,a)).side
  reg i a := h.reg (i,a)
  mass i a := c.mass (i,a)
  apart h' a b := c.grid.apart (fun e => h' (congrArg Prod.fst e))
  range i a := (c.proj (i,a)).flag_inRange h.range
  toll i a := by
    change c.toll R Y (i,a) ≤ ↑(2*R * ((c.toll R Y (i,a)).toReal / (2*R)) : ℝ)
    have : 0 < 2*R := mul_pos (by norm_num) h.radius
    rw [mul_div_cancel₀ _ this.ne', h.toll_cast]

lemma budget : (c.plan R Y).budget ≤ (R-1) * c.μ := by
  rw [budget_formula]
  have hm : H.mass / c.k ≤ 1 := by
    rw [div_le_one c.k_pos']
    rw [Box.mass, h.high.age, one_mul]
    exact H.band.len_le.trans ((show bandwidth ≤ 1 by norm_num [bandwidth]).trans
      (by exact_mod_cast c.k_pos))
  have hv : (∑ i, (c.toll R Y i).toReal) / (2*R) ≤ (R-3)*H.moment := by
    rw [div_le_iff₀' (mul_pos (by norm_num) h.radius), ← EReal.coe_le_coe_iff, coe_sum]
    simp only [h.toll_cast]
    exact h.sum_le
  calc
    _ ≤ (R-3) * c.μ + 2 * c.μ * 1 := by
      apply add_le_add
      · rw [μ, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hv c.k_pos'.le
      · exact mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) c.μ_pos.le)
    _ = _ := by ring

lemma activated {d : (c.plan R Y).Draw} (hd : d.Good δ (1+δ)) : s.Activated g R d.y := by
  have hb : Block H c.cut d.source :=
    Block.join _ (fun i => c.grid.block _) (fun _ _ e => c.grid.disjoint
      (fun he => e (congrArg Prod.fst he)))
  have hm : d.source.mass = c.μ := hd.mass.trans (c.plan_c R Y)
  refine ⟨h.radius, d.source, d.cut, ⟨hb.side, hd.active.reg, hm ▸ h.lo, hm ▸ h.hi,
    H, h.high, c.cut, h.limit, hb.sub, fun _ _ => hb.cell⟩, rfl, hd.fuel.trans ?_⟩
  rw [EReal.coe_le_coe_iff, hm]
  refine (mul_le_mul_of_nonneg_left h.budget (by linarith [h.pos])).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [h.pos, h.gap]) c.μ_pos.le

end Ready

end Canvas

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
