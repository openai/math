module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Turntable.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Inked
public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

/-!
# Rank units for the seed coupon
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Real

def Micro.seedTile (m : Micro) := exp (-(m.lg ^ (6.1:ℝ)))

lemma Micro.seedTile_pos (m : Micro) : 0 < m.seedTile := exp_pos _

lemma Micro.seedTile_side (m : Micro) (x : Chip) : ArchGrid.Wide x m m.seedTile := by
  have := m.lg_gt.le
  constructor
  · exact exp_le_exp.mpr (neg_le_neg (rpow_le_rpow_of_exponent_le this (by norm_num)))
  · apply le_max_of_le_left
    apply exp_le_exp.mpr
    apply neg_le_neg
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le this (by norm_num)

def Gears.tileVol (Q : Gears) (m : Micro) := Q.haar * m.seedTile ^ Q.g

lemma Gears.tileVol_pos (Q : Gears) (m : Micro) : 0 < Q.tileVol m :=
  mul_pos Q.haar_pos (pow_pos m.seedTile_pos _)

namespace Seed
open Mesh ArchGrid Pin

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {x : Chip} {m : Micro} (L : Lathe c x m) (Q : Gears)

namespace Lathe

abbrev density := Q.seedDensity c L.t x m

lemma density_pos : 0 < L.density Q := Q.seedDensity_pos ..

def cell := ∏ i, L.pace i

lemma cell_pos : 0 < L.cell := Finset.prod_pos fun _ _ => L.pace_pos _

lemma cell_le : L.cell ≤ 1 := Finset.prod_le_one₀
  (fun _ _ => (L.pace_pos _).le) (fun _ _ => L.pace_le _)

/-- Rank multiplier per group. -/
def kick := L.cell * (Q.tileVol m * L.density Q)

lemma kick_pos : 0 < L.kick Q :=
  mul_pos L.cell_pos (mul_pos (Q.tileVol_pos _) (L.density_pos Q))

lemma density_eq :
    L.density Q = Q.density x m * x.speed m ^ c.totalDim *
      ∏ i, (clock c L.t i)⁻¹ := by
  unfold density Gears.seedDensity clock ClockData.speed
  rw [Fintype.prod_sigma]
  simp

private lemma kick_eq :
    L.kick Q = factor Q x m m.seedTile * L.o.mass ^ c.totalDim := by
  have axis (i) : L.o.mass = L.pace i * (x.speed m * (clock c L.t i)⁻¹) := by
    have := (L.ht i).pos
    rw [Organ.mass,pace,d,Organ.slope]; field_simp
  have e : L.o.mass ^ c.totalDim =
      ∏ i, L.pace i * (x.speed m * (clock c L.t i)⁻¹) := by
    simp [← axis,c.card_osc]
  rw [kick,e,density_eq]
  simp only [cell,Gears.tileVol,factor,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    c.card_osc]
  ring

lemma kick_le : L.kick Q ≤ factor Q x m m.seedTile *
    oscFactor L.o.μ (L.o.equivCounts c.Osc) := by
  simp only [kick_eq,oscFactor,Organ.equivCounts,Finset.prod_const,Finset.card_univ,c.card_osc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ L.o.mass_pos.le L.o.counts.2.le _)
    (factor_pos _ _ _ m.seedTile_pos).le

abbrev Pixels := ListIdx Q x m m.seedTile L.o.μ

abbrev Lots := L.Pixels Q × L.o.Keys c.Osc

lemma lots_card [DecidableEq c.Osc] {k : ℝ}
    (h : Fintype.card (L.Pixels Q) ≤ k * factor Q x m m.seedTile) :
    Fintype.card (L.Lots Q) ≤
      (k * (L.o.μ^2)⁻¹ ^ c.totalDim) * L.kick Q := by
  have t : Fintype.card (L.o.Keys c.Osc) = (L.o.n + 1)^c.totalDim := by
    simp [Organ.Keys,Index,Fintype.card_pi,Organ.equivCounts,c.card_osc]
  have p : (L.o.n : ℝ) + 1 ≤ (L.o.μ^2)⁻¹ * L.o.mass := by
    have : (1:ℝ) ≤ L.o.n := by exact_mod_cast L.o.n_pos
    apply (le_inv_mul_iff₀ (sq_pos_of_pos L.o.hμ.pos)).mpr
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg L.o.μ),L.o.counts.1]
  rw [Fintype.card_prod,t,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,kick_eq]
  exact (mul_le_mul h (pow_le_pow_left₀ (by positivity) p _) (by positivity)
    (le_trans (by positivity) h)).trans (by rw [mul_pow]; exact le_of_eq (by ring))


lemma density_le (h : Q.density x m ≤ exp (m.lg ^ (8.1:ℝ))) :
    L.density Q ≤ exp (m.lg ^ 9) := by
  have ticks : ∏ i, (clock c L.t i)⁻¹ ≤ m.shoe ^ c.totalDim := by
    rw [← c.card_osc,← Finset.card_univ,← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => (inv_pos.mpr (L.ht i).pos).le)
      (fun i _ => by simpa using (inv_anti₀ (inv_pos.mpr m.shoe_pos) (L.ht i).1))
  rw [density_eq]
  apply (mul_le_mul_of_nonneg_left ticks (by positivity)).trans
  have d := L.card
  rw [c.card_osc] at d
  growth unfold [Chip.speed] [L.hm,d,L.o.chip,h,m.exp_lg]

end Lathe

end Seed
end OAI.NumberTheory.Langlands.LatticeModifications
