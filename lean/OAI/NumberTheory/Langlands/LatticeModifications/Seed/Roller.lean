module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Turntable
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Yard
public import OAI.NumberTheory.Langlands.LatticeModifications.SeedPatch.Patch

/-!
# Group counts

Archimedean × slope cartesian product grids in disjoint patches.
(Whether patches are genuinely disjoint in an application is not
enforced here.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed
open Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}
  {x : Chip} {m : Micro} {L : Lathe S.clock x m} {u δ : ℝ}
  {τ : Type} {P : τ → SeedPatch q s}

structure Roller (L : Lathe S.clock x m) (P : τ → SeedPatch q s) (u δ : ℝ) where
  loss : τ → ℝ
  low i : loss i ≤ L.a
  yard i : Yard S (P i).mask m δ
  hu : 0 < u

namespace Roller
variable (B : Roller L P u δ)

abbrev Tile := Σ i, Fin (B.yard i).n

def roll (i) := (L.grid (B.low i)).some

abbrev table : Turntable L u B.Tile where
  loss t := B.loss t.1
  roll t := B.roll t.1
  hu := B.hu

abbrev Group := B.table.Group

variable [Fintype τ]

private lemma card : (Fintype.card B.Group : ℝ) =
    ∑ i, (B.yard i).n * ((B.roll i).slopes.card : ℝ) := by
  rw [Fintype.card_sigma, Fintype.sum_sigma]
  simp [table]



variable {Q : Gears} (hq : Q.tileVol m = S.chart.mass m.seedTile)
include hq

private lemma footprint :
    Fintype.card B.Group * L.kick Q =
      (∑ i, (B.yard i).n * S.chart.mass m.seedTile * ((B.roll i).slopes.card * L.cell)) *
        L.density Q := by
  rw [card, Lathe.kick, hq, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma lower (hd : δ ≤ 1) :
    (1-δ) * (∑ i, (P i).area * (simplexVol L.v L.a - simplexVol L.v (B.loss i))) *
      L.density Q ≤ Fintype.card B.Group * L.kick Q := by
  rw [footprint B hq, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (L.density_pos Q).le
  rw [← mul_assoc]
  have := L.cell_pos
  exact mul_le_mul_of_nonneg (B.yard i).low (B.roll i).low
    (mul_nonneg (sub_nonneg.mpr hd) (P i).area_nonneg)
    (mul_nonneg (by positivity) this.le)

lemma upper :
    Fintype.card B.Group * L.kick Q ≤
      2 * (simplexVol L.v L.a + 1) * (∑ i, (P i).area) * L.density Q := by
  rw [footprint B hq, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (L.density_pos Q).le
  rw [mul_right_comm (2:ℝ)]
  exact mul_le_mul (B.yard i).high ((B.roll i).high.trans (by gcongr; exact L.cell_le))
    (mul_nonneg (by positivity) L.cell_pos.le)
    (mul_nonneg (by norm_num) (P i).area_nonneg)


end Roller

/-! ## Packet and array counts -/

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

def budget (v : c.Osc → ℝ) (a cost : ℝ) := cost * (2 * (simplexVol v a + 1))

lemma budget_pos {v : c.Osc → ℝ} {a cost} (vp : ∀ i, 0 < v i) (hc : 0 < cost) :
    0 < budget v a cost := by
  have := simplexVol_nonneg vp a
  unfold budget; positivity

open Real

variable [Fintype τ] {Q : Gears} {cost wind : ℝ}

/-- Numerical caps. Cost here means a bounded inefficiency (*not*
a price), giving an upper bound on the packet-cardinality-per-volume. -/
structure Wrapping (L : Lathe S.clock x m) (P : τ → SeedPatch q s)
    (Q : Gears) (cost wind : ℝ) : Prop where
  tile : Q.tileVol m = S.chart.mass m.seedTile
  cheap : m.Wrap cost
  budget_le : budget L.v L.a cost ≤ m.shoe
  area : ∑ i, (P i).area ≤ m.shoe
  density : L.density Q ≤ exp (m.lg ^ 9)
  wind_pos : 0 < wind
  wind_le : wind ≤ exp (m.lg ^ 18)

structure Packet (B : Roller L P u δ) (Q : Gears) (I : Type) [Fintype I] (cost wind : ℝ)
    : Prop where
  small : Fintype.card I ≤ m.lg / 8 * (L.kick Q * wind)
  card : Fintype.card (B.Group × I) ≤ exp (m.lg ^ 20)
  counted : Fintype.card (B.Group × I) ≤
    budget L.v L.a cost * ((∑ i, (P i).area) * L.density Q) * wind


lemma Wrapping.packet (h : Wrapping L P Q cost wind) (B : Roller L P u δ)
    {I : Type} [Fintype I] (hi : Fintype.card I ≤ cost * (L.kick Q * wind)) :
    Packet B Q I cost wind := by
  have cd : Fintype.card (B.Group × I) ≤
      budget L.v L.a cost * ((∑ i, (P i).area) * L.density Q) * wind := by
    rw [Fintype.card_prod, Nat.cast_mul]
    calc
      _ ≤ Fintype.card B.Group * (cost * (L.kick Q * wind)) := by gcongr
      _ = cost * (Fintype.card B.Group * L.kick Q) * wind := by ring
      _ ≤ cost * _ * wind := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (B.upper h.tile) h.cheap.pos.le) h.wind_pos.le
      _ = _ := by unfold budget; ring
  refine ⟨hi.trans ?_, cd.trans ?_, cd⟩
  · growth [h.cheap, h.wind_pos, L.kick_pos Q, L.hm]
  · -- replace area by positive bound first, for possible area=0
    have hb : 0 < budget L.v L.a cost := budget_pos L.vp h.cheap.pos
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h.area (L.density_pos Q).le) hb.le) h.wind_pos.le).trans ?_
    growth [hb,h.budget_le,L.density_pos Q,h.density,h.wind_pos,h.wind_le,L.hm]

/-! ## Coupon revenue target multiplier after losses -/

namespace Roller
variable (B : Roller L P u δ)

abbrev volume := ∑ i, (P i).area * (simplexVol L.v L.a - simplexVol L.v (B.loss i))

lemma volume_nonneg : 0 ≤ B.volume := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (P i).area_nonneg
  apply sub_nonneg.mpr
  rcases le_or_gt (B.loss i) 0 with h | h
  · rw [simplexVol_of_nonpos _ h]
    exact simplexVol_nonneg L.vp _
  rw [simplexVol_of_pos _ h, simplexVol_of_pos _ L.ha.pos]
  have : 0 < ∏ i, L.v i := Finset.prod_pos (fun _ _ => L.vp _)
  gcongr; exact B.low i

lemma target (hq : Q.tileVol m = S.chart.mass m.seedTile)
    {ε quota lot : ℝ} (hd : δ ≤ 1) (le : δ ≤ ε / 6)
    (hn : 0 ≤ quota) (ho : (1-δ)*quota ≤ lot) :
    (1-ε) * B.volume * (L.density Q * quota) ≤
      (1-δ)^4 * (Fintype.card B.Group * L.kick Q) * lot := by
  have h := sub_nonneg.mpr hd
  calc
    _ ≤ (1-δ)^6 * B.volume * (L.density Q * quota) := by
      have := B.volume_nonneg
      have := L.density_pos Q
      gcongr
      have z := one_add_mul_le_pow (show -2 ≤ -δ by linarith) 6
      rw [← sub_eq_add_neg] at z
      norm_num at z
      linarith
    _ = (1-δ)^4 * ((1-δ) * B.volume * L.density Q) * ((1-δ)*quota) := by ring
    _ ≤ _ := by
      have := L.kick_pos Q
      exact mul_le_mul (mul_le_mul_of_nonneg_left (B.lower hq hd) (by positivity)) ho
        (mul_nonneg h hn) (by positivity)

end Roller

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
