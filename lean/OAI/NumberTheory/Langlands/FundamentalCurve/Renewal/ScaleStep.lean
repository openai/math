module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Step
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ED.Scalar.Efficiency
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-!
# The focusing amplification step

Double a horizontal family by independent product and marking the sum.
Scale by time translation of factor 1/4. This restores the norm of each
height vector while halving both defects (mass of absolute deviation at
width zero can drop by more than half).

Cf. Paper 2, amplification in the renewal argument. We use powers of two
and binary products throughout, and dAbs (mean absolute deviation times
rank) for concentration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Arith

variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G} {s : Scalar R} {c : Bool}
variable {d : Type} [Fintype d]

variable [Division]

/-- Absolute deviation mass at width zero. -/
def dust {R : Arith} (A : Diagram d R.B) : ℝ := (A 0 : R.Bundle).dAbs 0

theorem dust_nonneg {R : Arith} [R.Compatible] (A : Diagram d R.B) : 0 ≤ dust A :=
  Bundle.dAbs_nonneg ..

/-- Internal/external gap on row x. -/
def flaw (m : PrimeMotion P G) (s : Scalar R) (c : Bool)
    (A : Diagram d (m.horiz c).R.B) (x : d → ℂ) : ℝ :=
  (gram A x x).re - ‖m.D.sub.hvec s c A x‖ ^ 2

namespace Ballroom

set_option backward.isDefEq.respectTransparency.types false in
omit [Division] in
private theorem dup : ∃ L : Matrix d (d ⊕ d) GaussRat,
    ∀ x, rowAct L x = leftRow x + rightRow x := by
  classical
  refine ⟨Matrix.of fun i j => if i = Sum.elim id id j then 1 else 0, fun x => ?_⟩
  funext j
  cases j <;> simp [rowAct_apply, Matrix.vecMul, dotProduct, leftRow, rightRow]

variable [Division.Laws] [PencilExtension.{0}] [DeviationAPI]
variable {A : Diagram d (m.horiz c).R.B}
variable (h : Ballroom m s c)
include h
local notation "H" => m.horiz c
local notation "σ" => m.scalar s c
local notation "V" => m.heightRep s c
local notation "mark" => m.D.sub.hvec s c
local notation "tr" => m.D.translate c

private theorem doubleStep (a : Step m s c A) :
    ∃ B, Step m s c B ∧
      (∀ x, mark B x = (2 : ℂ) • mark A x) ∧
      (∀ x, (gram B x x).re = 2 * ((gram A x x).re + ‖mark A x‖ ^ 2)) ∧
      dust B ≤ 2 * dust A := by
  let := h.coherent
  let := h.compatible
  obtain ⟨L,hL⟩ := dup (d := d)
  have ha := a.horizontal
  have hc := ha.cross h.scalar ha
  have p := ha.product_cross h.scalar ha
  have hb := hc.subst h.scalar L
  have ez : ((σ).cross A A).subst L 0 = (σ).cross A A 0 :=
    congrArg _ (Width.zero_pull L)
  refine ⟨_, ⟨hb,fun W => ?_⟩, ?_, ?_, ?_⟩
  · rw [hb.rank h.scalar W, ez, p.rank_zero, a.rank, one_mul]
  · intro x
    rw [m.D.sub.hvec_subst h.valid hc, hL, map_add,
      m.D.sub.hvec_left h.valid ha ha p, m.D.sub.hvec_right h.valid ha ha p, two_smul]
  · intro x
    rw [hc.gram_subst h.scalar, hL, ha.gram_plus h.scalar,
      m.D.sub.pair_eq_norm_sq h.valid ha]
    simp [-Complex.ofReal_pow]
  · unfold dust; rw [ez]
    let Y : (H).R.Bundle := A 0
    have i := p.splitting.isoAt (Set.mem_univ _) (Set.mem_univ _) Width.sum_zero_zero.symm
    rw [Bundle.dAbs_iso _ (Y.tensor Y) ((H).R.obj.iso i)]
    simpa only [add_zero, show Y.rank = 1 from a.rank 0, one_mul, two_mul] using
      Y.dAbs_tensor_le Y 0 0

variable {z : TimeGroup G} (hz : z.scale = 1/4)
include hz

private theorem half (a : Step m s c A) :
    ∃ B, Step m s c B ∧ dust B ≤ dust A / 2 ∧
      (∀ x, flaw m s c B x = flaw m s c A x / 2) ∧
      ∀ x, mark B x = (V).ρ z⁻¹ (mark A x) := by
  obtain ⟨C,b,add,g,e⟩ := h.doubleStep a
  have sim := h.translate z
  have v (x) : mark (C.post (tr z).bundleAF) x = (V).ρ z⁻¹ (mark A x) := by
    rw [h.ride b.horizontal, add, HilbRep.ride, hz,
      _root_.smul_apply, map_smul, smul_smul]
    have e : Real.sqrt (1/4) = 1/2 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [e]
    norm_num
  refine ⟨C.post (tr z).bundleAF, ⟨sim.horiz b.horizontal,
    fun W => (sim.rank (C W)).trans (b.rank W)⟩, ?_, ?_, v⟩
  · have ed := h.dAbs z (C 0) 0
    rw [mul_zero, hz] at ed
    refine ed.trans_le ?_
    change 1/4 * dust C ≤ _
    linarith
  · intro x
    rw [flaw, v, m.unitary_heightRep s c]
    have gg : gram (C.post (tr z).bundleAF) x x = _ := sim.gram_post b.horizontal x x
    rw [gg, Complex.re_ofReal_mul, hz, g, flaw]
    ring

theorem amplify (a : Step m s c A) (n : ℕ) :
    ∃ B, Step m s c B ∧ dust B ≤ dust A / 2^n ∧
      (∀ x, flaw m s c B x = flaw m s c A x / 2^n) ∧
      ∀ x, mark B x = (V).ρ (z⁻¹ ^ n) (mark A x) := by
  induction n with
  | zero =>
    simp only [pow_zero, div_one]
    exact ⟨A,a,le_rfl,fun _ => rfl,fun _ => ((V).ρ_one _).symm⟩
  | succ n ih =>
    obtain ⟨C,c₁,c₂,c₃,c₄⟩ := ih
    obtain ⟨B,b₁,b₂,b₃,b₄⟩ := h.half hz c₁
    refine ⟨B,b₁,b₂.trans ?_,?_,?_⟩
    · rw [pow_succ, ← div_div]
      gcongr
    · intro x; rw [b₃,c₃,pow_succ,← div_div]
    · intro x; rw [b₄,c₄,pow_succ',HilbRep.ρ_mul]

end Ballroom
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
