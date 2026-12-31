module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Load
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Reserve accounting

Worst-case fuel in terms of mass on each side; cross-fee control.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing

open Analysis.Langlands

open Logic.Langlands.Pulse Real
open scoped BigOperators

variable [Scope] [Clock]

section
variable [Tick] {L : Mill} {A : Alphabet} {r : Recipe L A}

def reserve (r : Recipe L A) : ℝ := 3 * (grep fuel + 4*r.N)

def tank (r : Recipe L A) : ℝ := reserve r * r.mass * r.crest

lemma reserve_nn (r : Recipe L A) (fp : 0 < grep fuel) : 0 ≤ reserve r := by
  have := N_pos r
  unfold reserve; positivity

lemma tank_nn (h : Law r) (fp : 0 < grep fuel) : 0 ≤ tank r :=
  mul_nonneg (mul_nonneg (reserve_nn r fp) h.mass_pos.le) h.crest_pos.le

lemma row_le {f : ∀ i, (plan r).Ω i → ℝ} {c : ℝ} (h : ∀ i a, f i a ≤ c) :
    ∑ i, ((plan r).law i).expect (f i) ≤ r.N * c := by
  calc
    _ ≤ ∑ _i : (plan r).ι, c :=
      Finset.sum_le_sum fun i _ => FinLaw.expect_le _ fun a _ => h i a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl

lemma budget (h : Law r) (fp : 0 < grep fuel) :
    (plan r).budget ≤ tank r / 3 := by
  rw [Surface.Plan.budget, c_eq]
  calc
    _ ≤ r.N * (grep fuel * (r.m * r.crest)) +
          2 * r.mass * (r.N * (2*r.crest)) := by
      refine add_le_add (row_le fun i a => ?_) (mul_le_mul_of_nonneg_left
        (row_le fun i a => ?_) (mul_nonneg (by norm_num) h.mass_pos.le))
      · change grep fuel * (r.band (i,a.1)).vol r.side ≤ _
        rw [Band.vol, h.good.mass]
        have := h.mpos
        gcongr
        exact crest_ge ..
      · exact (h.works.law.other (h.band (i,a.1)) _).trans
          (mul_le_mul_of_nonneg_left (crest_ge ..) (by norm_num))
    _ = _ := by unfold tank reserve Recipe.mass; ring

structure Charge (d : (plan r).Draw) : Prop where
  active : d.source.Active
  mass : d.source.mass = r.mass
  low : L.F.fuel d.cut ≤ ↑(tank r)

lemma charge (h : Law r) (fp : 0 < grep fuel) {d : (plan r).Draw} (g : pass r d) :
    Charge d := by
  obtain ⟨f, f0, f3, g⟩ := g
  refine ⟨g.active, g.mass.trans (c_eq _), g.fuel.trans (EReal.coe_le_coe ?_)⟩
  calc
    _ ≤ 3 * (tank r / 3) :=
      mul_le_mul_of_nonneg f3 (budget h fp) f0 (div_nonneg (tank_nn h fp) (by norm_num))
    _ = _ := by ring

lemma side (d : (plan r).Draw) : d.source.side = r.side := rfl

def stretch {S : Static} {X : Screen S} (x : X.Flag A) :=
  (x.scale (2*cap)).addConst (-cap)

lemma map_stretch {S : Static} {X Y : Screen S} (b : Beam X Y) (x : X.Flag A) :
    b.flag (stretch x) = stretch (b.flag x) := by
  simp only [stretch, Beam.flag_addConst, Beam.flag_scale]

lemma y_eq (d : (plan r).Draw) : d.y = stretch (L.F.resp d.cut) := by
  apply Score2.toScore_injective
  exact (Score.addConst_eq_add ..).symm

lemma toll_stretch {S : Static} {X : Screen S} (f : Fee X) {x : X.Flag A} (hx : x.Bounded)
    {a : ℝ} (h : f.pay x ≤ ↑a) : f.toll cap (stretch x) ≤ ↑(2*cap*a : ℝ) := by
  have b : (x.scale (2*cap)).Bounded := hx.scale _
  have c : 0 ≤ 2*cap := by linarith [cap_ge]
  rw [Fee.toll, stretch, Fee.pay_addConst f b, add_assoc, ← EReal.coe_add,
    neg_mul, neg_add_cancel, EReal.coe_zero, add_zero, Fee.pay_scale _ _ c,
    EReal.coe_mul _ a]
  exact mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr c)

lemma opposite (h : Law r) {d : (plan r).Draw} (g : Charge d) :
    (L.F.cost r.side.flip).pay d.y ≤ ↑(2*cap * reserve r * r.crest : ℝ) := by
  have w := h.works.sound
  have c := w.cross g.active _ _ g.low
  have m := h.mass_pos
  rw [side, g.mass, show tank r / r.mass = reserve r * r.crest by unfold tank; field_simp] at c
  have a := toll_stretch _ (w.range_resp g.active d.cut).bounded c
  rwa [← y_eq, Fee.toll, w.cost_total, mul_zero, EReal.coe_zero, add_zero, ← mul_assoc] at a

end

lemma cap_moderate : Moderate fuel (glim cap) := by rw [glim_cap]; exact credit.moderate

lemma two_cap : Moderate fuel (glim (2*cap)) := by
  rw [glim_mul,glim_ofNat]
  exact (limited_ofNat _).moderate.mul cap_moderate

variable {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
variable {r : ∀ [Tick], Recipe L A}

lemma Setup.reserve_small (h : Setup r) : Moderate fuel (glim (reserve r)) := by
  simp only [reserve,glim_mul,glim_add,glim_ofNat,glim_grep]
  exact (limited_ofNat _).moderate.mul (moderate_self.add
    ((limited_ofNat _).moderate.mul (credit.moderate.trans h.size)))

namespace Success

variable {d : ∀ [Tick], (plan r).Draw}
variable (h : Success d)
include h

lemma charged : Often (Charge d) := by
  pulse [h.law,fuel_pos,h.passed] with l f p
  exact charge l f p

lemma cross : Costs fuel r.crest ((L.F.cost r.side.flip).pay d.y) := by
  refine ⟨2*cap * reserve r, ?_, ?_⟩
  · rw [glim_mul]; exact two_cap.mul h.reserve_small
  · pulse [h.law,h.charged] with l g
    exact opposite l g

end Success

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing
