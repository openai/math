module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Ballroom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ED.Scalar.Efficiency

/-!
# Rank-one horizontal samples

We normalize to rank one by tensoring with a neutral spectator. This leaves
the height data unchanged and rescales deviations by the same factor as rank.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace

open Filter Topology Arith

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G} {s : Scalar R} {c : Bool}
variable {d : Type} [Fintype d]
local notation "H" => m.horiz c
local notation "σ" => m.scalar s c
local notation "V" => m.heightRep s c
local notation "mark" => m.D.sub.hvec s c
local notation "tr" => m.D.translate c

/-- Rank one horizontal diagram. -/
structure Step (m : PrimeMotion P G) (s : Scalar R) (c : Bool)
    (A : Diagram d (m.horiz c).R.B) : Prop where
  horizontal : (m.scalar s c).Horizontal A
  rank (W) : brank (A W) = 1

/-- Properties needed from normalization. -/
structure NormalStep (m : PrimeMotion P G) (s : Scalar R) (c : Bool)
    (A B : Diagram d (m.horiz c).R.B) : Prop extends Step m s c B where
  vec : m.D.sub.hvec s c B = m.D.sub.hvec s c A
  gr : gram B = gram A
  deg (W) : bdeg (B W) = bdeg (A W) / brank (A W)
  neg (W t) :
    (B W : (m.horiz c).R.Bundle).dNeg t =
      (A W : (m.horiz c).R.Bundle).dNeg t / brank (A W)

namespace Ballroom

variable [Division.Laws] [PencilExtension.{0}]
variable {A : Diagram d (m.horiz c).R.B}
variable (h : Ballroom m s c)
include h

theorem mark_eq (ha : (σ).Horizontal A)
    {e : Type} [Fintype e] {B : Diagram e (H).R.B} (hb : (σ).Horizontal B)
    {x y} (eq : (σ).vec A x = (σ).vec B y) :
    mark A x = mark B y := by
  let := h.coherent
  let := h.compatible
  apply Subtype.ext
  exact (m.D.sub.coe_hvec s c ha x).trans <|
    (h.realize.vec_post_one ha x).trans <| (congrArg _ eq).trans <|
      ((m.D.sub.coe_hvec s c hb y).trans (h.realize.vec_post_one hb y)).symm

variable [DeviationAPI]

theorem normal (ha : (σ).Horizontal A) :
    ∃ B, NormalStep m s c A B := by
  let := h.coherent
  let := h.compatible
  obtain ⟨X,n,r⟩ := h.weights _ (inv_pos.mpr ha.pos)
  have r' (W) : X.rank = (brank (A W))⁻¹ := by rw [ha.rank h.scalar]; exact r
  have xp : 0 < brank (R := (H).R) X :=
    (inv_pos.mpr ha.pos).trans_eq r.symm
  let Y : (H).R.B := X
  have ry (W) : brank Y = _ := r' W
  have hb := ha.spect h.scalar xp
  refine ⟨_, ⟨hb, fun W => ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (brank_tensor (A W) Y).trans (by
      rw [ry W]; exact mul_inv_cancel₀ (ha.pos_every h.scalar W).ne')
  · exact LinearMap.ext fun x => h.mark_eq hb ha (ha.vec_spect h.scalar xp x)
  · exact funext fun x => funext (ha.gram_spect h.scalar xp x)
  · exact fun W => (bdeg_tensor (A W) Y).trans (by
      rw [show bdeg Y = 0 from n.deg, ry W, div_eq_mul_inv, mul_zero, zero_add])
  · have neg : X.dNeg 0 = 0 := le_antisymm
      ((X.dNeg_le_dAbs 0).trans_eq (X.neutral_iff_dAbs.mp n)) (X.dNeg_nonneg 0)
    have avg : X.avg = 0 := by rw [Bundle.avg, n.deg, zero_div]
    intro W t
    rw [div_eq_inv_mul, ← r' W]
    apply le_antisymm
    · have f := Bundle.dNeg_tensor_le (A W) X t 0
      rw [add_zero, neg, mul_zero, add_zero] at f
      exact f
    · have f := Bundle.dNeg_tensor_ge (A W) X t
      rw [avg, add_zero] at f
      exact f

variable [DecidableEq d]

theorem dense_step :
    Dense {v : d → V | ∃ A, Step m s c A ∧ ∀ i, mark A (Pi.single i 1) = v i} := by
  let := h.coherent
  let := h.compatible
  refine (dense_pi (Set.univ : Set d) (fun _ _ =>
    m.D.sub.dense_hvec h.valid c)).mono ?_
  intro v hv
  choose A ha e using fun i => hv i (Set.mem_univ i)
  obtain ⟨B,hb,f⟩ := h.scalar.combine A ha
  obtain ⟨C,hc⟩ := h.normal hb
  refine ⟨C,hc.toStep,fun i => ?_⟩
  rw [hc.vec]
  exact (h.mark_eq hb (ha i) (f i).1).trans (e i).symm

end Ballroom
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
