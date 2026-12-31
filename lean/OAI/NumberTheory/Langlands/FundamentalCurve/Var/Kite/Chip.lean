module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.Weak
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.PinContinuous

/-!
# The charged slide
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

open scoped ENNReal
open Slide

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
variable (K : Kite M ι L) {n : ℕ}

variable [CutOK L] (G : FlagChain L n) (Y : M.Sq ι)
  (B : ℝ) (C : ∀ i, G.Cell i)

def charged (i) (U : G.Cell i) :=
  K.cell G Y i U + B * rk (U ⊓ C i)

/-- Center of a tilted vertical piece. -/
def center (i) :=
  K.slope G Y i + B * (rk (C i) / G.mass i)

lemma center_eq (i) :
    K.charged G Y B C i ⊤ = G.mass i * K.center G Y B C i := by
  rw [charged, top_inf_eq, ← total, total_eq, center, mul_add]
  congr 1
  by_cases h : G.mass i = 0
  · have e : rk (C i) = 0 :=
      le_antisymm (by simpa [G.rk_top_cell, h] using rk_mono (le_top (a := C i))) (rk_nonneg _)
    simp [e]
  · field_simp

omit [CutOK L] in
lemma charge_center (i x) :
    ((K.room x).bench G Y i).tilt B (C i) =
      fun U => K.charged G Y B C i U - K.center G Y B C i * rk U := by
  ext U
  rw [Pin.Bench.tilt, charged, center, G.rk_top_cell]
  change K.cell G Y i U - K.slope G Y i * rk U + _ = _
  ring

namespace Play

variable {K G Y} {A : ℝ} (P : K.Play G Y A)

def tilted (P : K.Play G Y A) (i) := tilt (P.base i) B (C i)

variable {B} (hb : 0 ≤ B)
include hb

lemma tilt_fits (i) :
    Fits (K.rc G i) (K.charged G Y B C i) (P.tilted B C i) :=
  (P.fit i).tilt hb _

lemma tilt_total (i) :
    (P.tilted B C i).total = K.total G Y i + B * rk (C i) := by
  rw [(P.tilt_fits C hb i).total, charged, top_inf_eq]; rfl

include P in
lemma tilt_finite (i) : FiniteFuel (K.rc G i) (K.charged G Y B C i) :=
  (P.finite i).tilt hb _

lemma tilt_energy (i) : (P.tilted B C i).energy ≠ ∞ := by
  rw [(P.tilt_fits C hb i).energy]
  exact (P.tilt_finite C hb i).ne

lemma tilted_cert (hc : ∀ i, K.reg (C i).val) :
    Certificate (K.W G) (fun v => M.fee Y v v) (fun x => P.mixed x x)
      (K.total G Y) (fun i => (P.tilted B C i).profit) A (K.penalty G B C) := by
  have e : (fun i => (P.tilted B C i).profit) = K.call G Y B C :=
    funext (fun i => (P.tilt_fits C hb i).profit)
  rw [e]
  exact P.fly G P.reg Y P.pd B hb C hc

lemma residual_price (x) :
    (∑ i, ((K.room x).bench G Y i).residual B (C i)) =
      pieceCoreCost G (P.tilted B C) (K.center G Y B C) +
        pieceCost G (P.tilted B C) (K.center G Y B C) / B := by
  rw [pieceCoreCost, pieceCost, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let d := K.charged G Y B C i
  let p := K.rc G i
  let s := K.center G Y B C i
  have e : rawProfit p (fun U => d U - s * rk U) 0 = rawProfit p d s := by
    simpa [sub_eq_add_neg] using rawProfit_shift (p := p) (d := d) (-s) 0
  have f := P.tilt_fits C hb i
  rw [Pin.Bench.residual, K.charge_center, f.total, f.energy, f.profit]
  change 2 * rawProfit p (fun U => d U - s * rk U) 0 + (about p d s).toReal / B =
    (2 * rawProfit p d s - d ⊤ + G.mass i * s) +
      ((fuel p d).toReal - 2 * s * d ⊤ + G.mass i * s ^ 2) / B
  have hs : d ⊤ = G.mass i * s := K.center_eq ..
  rw [e, about_real f.isRaw (P.tilt_finite C hb i).ne s, G.rk_top_cell, hs,
    sub_add_cancel]
  rw [← hs]

omit hb

omit [CutOK L] in
lemma deficit_price (x) (a : Fin n → ℝ) :
    let u := K.vel G Y x
    let g := K.slope G (M.square x)
    (K.room x).residualEuler G Y = P.mixed x x +
        ∑ i, (G.mass i *
          (K.m G i x (u i) + K.m G i (u i) x - M.fee Y (u i) (u i) -
            a i * (K.m G i x x - g i)) - g i * K.total G Y i) := by
  intro u g
  rw [Pin.Room.residualEuler, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (fun z => P.mixed x x + z) (Finset.sum_congr rfl (fun i _ => ?_))
  have eq : g i = K.m G i x x := rfl
  change -(G.mass i * M.cost (K.mean G i) (M.square x) Y) = _
  have eul : K.m G i x (u i) + K.m G i (u i) x - M.fee Y (u i) (u i) -
      K.slope G Y i * K.m G i x x = -M.cost (K.mean G i) (M.square x) Y :=
    P.pd.euler_pace _ x
  rw [← mul_neg, ← eul, eq, K.total_eq]
  ring

private lemma costs {B T a : ℝ} (hb : 0 < B) (ht : 0 < T) (ha : 0 ≤ a) (w u : ℝ) :
    let k := B/(2*T)
    k/2*a + w/(2*k) + T*u + B*a/(4*T) ≤ 8 * B/T*a + T*(u + w/B) := by
  dsimp
  have h : 0 ≤ B*a/T := by positivity
  field_simp
  nlinarith

variable [Theorem.{0, 0, 0}] [ChargedTheorem.{0, 0, 0}]

include P

lemma chip {x} (hx : M.PD (Y - M.square x)) : (K.room x).Chip G Y := by
  intro B T hB hT V C hv hc
  let a := K.center G Y B C
  let g := K.slope G (M.square x)
  nth_rw 1 [P.deficit_price x a]
  rw [P.residual_price C hB.le x]
  have h := ChargedTheorem.bound G K.h G (P.tilted B C) P.ends (fun _ => rfl)
    (K.m G) P.means (P.tilt_energy C hB.le) (M.fee Y) P.mixed A
    P.bounds.nonneg P.bounds.pos P.bounds.neg B hB.le
    (fun i => rk (C i)) (K.total G Y) (P.tilt_total C hB.le)
    (K.pin G C) (fun i _ hl => Flying.continuous_pin P.fly P.toLaws P.reg C i (hc i) hl.le)
    (fun i z s t _ hl => P.toLaws.pin_mid P.reg hl.le C i z s t)
    (P.tilted_cert C hB.le hc)
    x (K.vel G Y x) g a (K.budget G Y x) T (B/(2*T)) hT (by positivity)
    (P.avg hx)
  refine le_trans ?_ (h.trans (costs hB hT (P.budget_nonneg hx) _ _))
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i _ => ?_)) hB.le)
  apply le_trans _ (P.toLaws.le_pin P.reg (show 0 ≤ 2*T by positivity) C i x (g i) (V i) (hv i))
  rw [fee, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_rfl

end Play
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite
