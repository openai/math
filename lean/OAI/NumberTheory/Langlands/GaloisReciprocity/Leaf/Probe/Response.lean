module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Flash
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.IsMass.ScoreSplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-! Response criterion on probes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open ArithmeticIntersections OrderDual _root_.MeasureTheory Arith
open scoped Ac

variable {R : Arith} {v : R.Place}

namespace Probe

variable {K : Sky} {S : Static} {k : Seat R K} {F : Surface K S}
  {X : Shape K} {d : ℝ} (P : Probe k F X v d)
  {A : Alphabet} (x y : (F.slot X).Cut A)


abbrev box (A : Alphabet) : R.C := v.reduce (-d) 0 (P.space A).obj

def spot : (Sb (P.box A))ᵒᵈ := toDual (v.canSpec.sp _ _ _ (P.read x).ofDual)

def mass (e : v.Eval) (z : (Sb (P.box A))ᵒᵈ) : ℝ :=
  e.len (P.box A) - e.len z.ofDual.obj

/-- Evaluation identifies lengths. -/
structure Calibrated : Prop where
  val {A : Alphabet} (e) : IsMass (P.mass (A := A) e)
  len {A : Alphabet} (e) (x : (F.slot X).Cut A) : P.mass e (P.spot x) = d * rk (P.read x)

theorem spot_mono [v.canSpec.Good] : Monotone (P.spot (A := A)) :=
  fun _ _ h => v.canSpec.sp_mono _ _ _ (P.read_mono h)

theorem ol_int : Integrable (P.sensor.ol x y) v.law :=
  (v.integrable_len _).sub (v.integrable_len _)

variable {P}

theorem Calibrated.nn (h : P.Calibrated) (e) : 0 ≤ P.sensor.ol x y e :=
  (h.val e).nn (P.spot x ⊓ P.spot y)

variable [v.canSpec.Good]

theorem Calibrated.lip (h : P.Calibrated) {L : ℝ} (hl : 0 ≤ L)
    (hb : ∀ u v : (F.slot X).Cut A, v ≤ u →
      d * (rk (P.read u) - rk (P.read v)) ≤ L * (rk u - rk v))
    (x' y' : (F.slot X).Cut A) (e) :
    P.sensor.ol x y e - P.sensor.ol x' y' e ≤ L * (rdist x x' + rdist y y') := by
  have step (x x' : (F.slot X).Cut A) :
      P.mass e (P.spot x) - P.mass e (P.spot (x ⊓ x')) ≤ L * rdist x x' := by
    rw [h.len, h.len, ← mul_sub]
    exact (hb _ _ inf_le_left).trans (mul_le_mul_of_nonneg_left (gap_le_rdist ..) hl)
  rw [mul_add]
  exact le_trans
    (sub_le_sub le_rfl ((h.val e).mono (inf_le_inf
      (P.spot_mono (inf_le_right (a := x) (b := x')))
      (P.spot_mono (inf_le_right (a := y) (b := y'))))))
    (((h.val e).step (P.spot_mono inf_le_left) (P.spot_mono inf_le_left)).trans
      (add_le_add (step x x') (step y y')))

theorem Calibrated.split (h : P.Calibrated) {p q : Shutter K}
    (hd : Disjoint p.set q.set) {e}
    (hz : P.sensor.ol (p.cut (⊤ : (F.slot X).Cut A)) (q.cut ⊤) e = 0) :
    P.sensor.ol ((p ⊔ q).cut x) ((p ⊔ q).cut y) e =
      P.sensor.ol (p.cut x) (p.cut y) e + P.sensor.ol (q.cut x) (q.cut y) e := by
  have sub (p : Shutter K) (x : (F.slot X).Cut A) :
      P.spot (p.cut x) ≤ P.spot (p.cut ⊤) :=
    P.spot_mono (inf_le_inf_left _ le_top)
  have join (x : (F.slot X).Cut A) :
      P.spot (p.cut x) ⊔ P.spot (q.cut x) ≤ P.spot (p.cut x ⊔ q.cut x) :=
    sup_le (P.spot_mono le_sup_left) (P.spot_mono le_sup_right)
  have sum (x : (F.slot X).Cut A) :
      P.mass e (P.spot (p.cut x ⊔ q.cut x)) =
        P.mass e (P.spot (p.cut x)) + P.mass e (P.spot (q.cut x)) := by
    rw [h.len, h.len, h.len, P.read_sup, ← mul_add, ← rk_sup_add_rk_inf,
      P.read_disjoint (Shutter.cut_disjoint _ _ P.law x hd x), (show rk (⊥ : (P.space A).Cutᵒᵈ) = 0 by
        rw [← P.read_bot, P.rk_read]
        simpa using Side.mass_congr .low (g := 0) (P.law.occ_bot (A := A) (X := X))), add_zero]
  rw [Shutter.sup_cut _ _ P.law, Shutter.sup_cut _ _ P.law]
  exact (h.val e).split hz (sub _ _) (sub _ _) (sub _ _) (sub _ _)
    (join x) (join y) (sum x) (sum y)

theorem Calibrated.responds (h : P.Calibrated) {L : ℝ} (hl : 0 ≤ L)
    (hb : ∀ {A : Alphabet} (u v : (F.slot X).Cut A), v ≤ u →
      d * (rk (P.read u) - rk (P.read v)) ≤ L * (rk u - rk v))
    (hz : ∀ {p q : Shutter K} {e : v.Eval},
      (∀ z ∈ p.set, ∀ w ∈ q.set, ¬ (P.walk e).r z w) →
      ∀ (A : Alphabet), P.sensor.ol (p.cut (⊤ : (F.slot X).Cut A)) (q.cut ⊤) e = 0) :
    P.sensor.Responds L where
  nn x y := h.nn x y
  int := P.ol_int
  rest_nn := P.rest_nn
  rest_mono := P.rest_mono
  lip x y := h.lip x y hl hb
  rot x y := P.rot x y
  island {_ _ e} hw {_} x y := h.split x y
    (Set.disjoint_left.mpr fun z hz₁ hz₂ => hw z hz₁ z hz₂ ((P.walk e).refl z)) (hz hw _)

end Probe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
