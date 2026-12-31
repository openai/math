module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.Pulse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.Meter
import OAI.NumberTheory.Langlands.Meter.Split

/-!
# Cost of jet layers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

namespace Player

variable (h : r.Player C Y)
include h

local notation "S₀" => r.S B w
local notation "T" => C.tensor (r.S B w)
local notation "col" => AF.sub (tLeft C.gen)
local notation "cyl" => AF.sub (tRight (Bundle.gen (r.S B w)))
local notation "J" => r.arrayJet B w C Y

variable [Ambient R] {a b c u v : (r.S B w).Cut}
local notation "layer" x:arg y:arg => grCut (col x) (col y) J

lemma bot (B w) : h.Plate (⊥ : (r.S B w).Cut) := by
  refine ⟨Bundle.rational_bot _, (h.ready.meter B w).splits_bot, ?_⟩
  rw [AF.sub_bot, inf_bot_eq, Sb.rk_bot, Sb.rk_bot, mul_zero]

lemma top (B w) : h.Plate (⊤ : (r.S B w).Cut) := by
  refine ⟨Bundle.rational_top _, h.ready.splits_top B w, ?_⟩
  rw [AF.sub_top, inf_top_eq, h.jet_rank, Sb.rk_top]
  rfl

variable {h}

private lemma Plate.split (x : h.Plate a) : (h.ready.meter B w).Splits a := x.splits

lemma Plate.inf (x : h.Plate a) (y : h.Plate b) : h.Plate (a ⊓ b) :=
  ⟨x.rational.inf y.rational, x.split.inf y.split, (h.tight _).mp (x.tight.inf y.tight)⟩

lemma Plate.sup (x : h.Plate a) (y : h.Plate b) : h.Plate (a ⊔ b) :=
  ⟨x.rational.sup y.rational, x.split.sup y.split, (h.tight _).mp (x.tight.sup y.tight)⟩

omit [Ambient R] in
lemma Plate.den (x : h.Plate a) : (T).Rational (col a) := x.rational.left_cyl C

omit [Ambient R] in
lemma Plate.grade (x : h.Plate a) (y : h.Plate b) : (T).Rational (layer a b) :=
  ((h.jet_rational B w).inf y.den).sup x.den

lemma cap (x : h.Plate a) (y : h.Plate b) (ab : a ≤ b) :
    Cap C (S₀) a b (layer a b) (rk Y) ∧
    rk (layer a b) - rk (col a) = rk Y * (rk b - rk a) := by
  have m := (tLeft C.gen).sub_mono (X := (S₀).gen)
  refine ⟨⟨x.rational, y.rational, ab, le_grCut, grCut_le (m ab), rk_nonneg _, ?_⟩, ?_⟩
  · intro d l u
    rw [grCut_inf (m l) (m u), rk_grCut_sub (m l), x.exact, mul_sub]
    exact sub_le_sub_right (h.balance d) _
  · rw [rk_grCut_sub (m ab), x.exact, y.exact, mul_sub]

/-- Excess degree after paying base and two predicted terms. -/
def burden (_ : r.Player C Y) (a b : (S₀).Cut) :=
  (T).rd (layer a b) - (T).rd (col a) - rk Y * ((S₀).rd b - (S₀).rd a) -
    (r.M B w b - r.M B w a) * C.rd Y

omit [Ambient R] in
lemma burden_diag (a : (S₀).Cut) : h.burden a a = 0 := by simp [burden]

omit [Ambient R] in
lemma burden_split (x : h.Plate a) (y : h.Plate b) (z : h.Plate c)
    (ab : a ≤ b) (bc : b ≤ c) :
    h.burden a c ≤ h.burden a b + h.burden b c ∧
    (h.burden a b + h.burden b c ≤ h.burden a c →
      (T).sat (layer a c) ⊔ (T).sat (col b) = (T).sat (layer b c)) := by
  have l := (tLeft C.gen).sub_mono ab
  have m := (tLeft C.gen).sub_mono bc
  unfold burden
  constructor
  · have e := (x.grade z).rd_super y.den
    rw [grCut_sup l, grCut_inf l m] at e
    linarith only [e]
  · intro e
    rw [← grCut_sup l]
    exact (x.grade z).sat_sup_of_rd_le y.den
      (by rw [grCut_sup l, grCut_inf l m]; linarith only [e])

lemma side (A : h.Plate a) (D : h.Plate b) (x : h.Plate u) (y : h.Plate v)
    (uv : u ≤ v) {z E ε} (s : h.Step z E ε u v) :
    let p := grCut a b u; let q := grCut a b v
    p ⊓ r.mask B w Eᶜ = q ⊓ r.mask B w Eᶜ ∧
      dist (layer p q) (grCut (col p) (col q) (cyl (h.model z))) ≤ (rk v - rk u) * ε := by
  dsimp only
  constructor
  · change _ ⊓ (h.ready.meter B w).cell Eᶜ = _ ⊓ (h.ready.meter B w).cell Eᶜ
    rw [grCut, grCut, (x.inf D).split.sup_inf_cell A.split, (y.inf D).split.sup_inf_cell A.split,
      inf_right_comm u, inf_right_comm v]
    congr 2; exact s.loc
  · exact ((h.pulse B w).err_grCut (h.flat z)
      A.tight D.tight x.tight y.tight uv).trans s.dist

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
