module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Panel
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalFixedAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Step
import OAI.NumberTheory.Langlands.ED.Pinch

/-!
# Sampling a fixed parade

As profile support tends to the identity and cost is little-o of
mass, the slot vectors tend to the realized vectors. This forces
the realized vectors to belong to even the uncompleted horizontal
height. By adjusting external widths, we can also approximate by
families on the horizontal stage, with an actual nonnegative slope
condition at the chosen base width.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Filter Topology Arith

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {d : Type} [Fintype d]
variable {F : Parade P L G d}

variable {c : Bool} {v : (d → ℂ) →ₗ[ℂ] m.height s c}

theorem slot_limit (r : F.Realizes l m s v) {g} (t : l.Tip g 1)
    (w : ℕ → ℝ) (x) :
    Tendsto (fun n => s.vec (F.slot (w n) (g n)) x) atTop (𝓝 (v x).val) := by
  have a := (m.height s c).subtypeL.continuous.continuousAt.tendsto.comp
    (t.mean (m.heightRep s c) (v x))
  refine a.congr fun n => ?_
  change (m.height s c).subtypeL (_ • _) = _
  rw [map_smul]
  change _ • Subtype.val _ = _
  rw [← r.vec (w n) (t.ok n) (t.pos n) x, inv_smul_smul₀]
  exact_mod_cast (t.pos n).ne'

variable [Division.Laws] [PencilExtension.{0}]

namespace Host

variable (k : Host l m s)
include k

theorem extends_mem (r : F.Realizes l m s v) (c') (x) :
    (v x).val ∈ m.height s c' := by
  obtain ⟨g,t⟩ := k.tip
  exact (m.D.sub.isClosed_height s c').mem_of_tendsto (slot_limit r t (fun _ => 0) x)
    (.of_forall fun n => (k.guest r.toValid).slot_mem c' 0 (t.ok n) (t.pos n) x)

theorem height_le
    (p : ∀ u : (Unit → ℂ) →ₗ[ℂ] m.height s c, ∃ F : Parade P L G Unit, F.Realizes l m s u)
    (c') :
    m.height s c ≤ m.height s c' := by
  intro x hx
  let u := (LinearMap.proj () : (Unit → ℂ) →ₗ[ℂ] ℂ).smulRight
    (⟨x,hx⟩ : m.height s c)
  obtain ⟨_,r⟩ := p u
  have e : u 1 = ⟨x,hx⟩ := one_smul ℂ _
  have j := k.extends_mem r c' 1
  rw [e] at j
  exact j

end Host

variable [DeviationAPI]
local notation "H" => m.horiz c
local notation "σ" => m.scalar s c
local notation "V" => m.heightRep s c
local notation "mark" => m.D.sub.hvec s c
local notation "tr" => m.D.translate c

omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
private theorem pinch (b : Ballroom m s c) (A : ℕ → Diagram d (H).R.B)
    (h : ∀ n, Step m s c (A n)) {U : Width d} (u : (d → ℂ) →ₗ[ℂ] s.H)
    (hn : ∀ n, Bundle.dNeg (R := (H).R) (A n U) 0 = 0)
    (hd : Tendsto (fun n => bdeg (A n U)) atTop (𝓝 0))
    (hv : ∀ x, Tendsto (fun n => (mark (A n) x).val) atTop (𝓝 (u x)))
    (hg : ∀ x y, Tendsto (fun n => gram (A n) x y) atTop (𝓝 ⟪u y, u x⟫_ℂ)) :
    Approximates m s c A U u := by
  let := b.compatible
  refine ⟨fun n => (h n).horizontal, fun n => (h n).rank, hn, ?_,
    fun x => (hv x).congr fun n => m.D.sub.coe_hvec s c (h n).horizontal x, hg⟩
  refine peaks_all A b.scalar (fun n => (h n).horizontal) (fun n => (h n).rank)
    (isScore_score u) (U := U) ?_ ?_ ?_
  · rw [sub_self]
    refine ⟨tendsto_const_nhds.congr (fun n => ((h n).rank U).symm), hd.congr fun n => ?_⟩
    erw [Bundle.dAbs, hn, add_zero]
    have e := hn n
    erw [Bundle.dNeg, zero_mul, sub_zero, sub_eq_zero] at e
    exact e.symm
  · intro x
    dsimp only
    rw [score_sq, ← @inner_self_eq_norm_sq ℂ]
    exact Complex.continuous_re.continuousAt.tendsto.comp (hg _ _)
  · intro x
    dsimp only
    rw [score_sq]
    exact ((hv _).norm.pow 2).congr fun n =>
      congrArg (· ^ 2) (b.norm_mark (h n).horizontal _)

theorem Host.approximates (k : Host l m s) (r : F.Realizes l m s v)
    (U : Width d) :
    ∃ A, Approximates m s c A U ((m.height s c).subtype.comp v) := by
  have h := k.guest r.toValid
  obtain ⟨g,t⟩ := k.tip
  let w n := (g n).mass + (g n).mass - F.shift U
  choose A a using fun n =>
    (k.ball c).normal (h.horizontal c (w n) (t.ok n) (t.pos n))
  refine ⟨A,pinch (k.ball c) A (fun n => (a n).toStep) _ ?_ ?_ ?_ ?_⟩
  · intro n
    rw [(a n).neg, h.neg c _ (t.ok n), zero_div]
    simpa [w] using t.pos n
  · have j := t.cost.add t.moment
    rw [add_zero] at j
    apply j.congr
    intro n
    rw [(a n).deg, h.deg c _ (t.ok n), h.rank c _ (t.ok n)]
    rw [add_div]
    dsimp only [w]
    rw [sub_add_cancel, add_sub_cancel_right, mul_div_cancel_left₀ _ (t.pos n).ne']
  · intro x
    refine (slot_limit r t w x).congr fun n => ?_
    rw [(a n).vec]
    exact (h.mark_eq c _ (t.ok n) (t.pos n) x).symm
  · intro x y
    have j := (t.moment_div.ofReal).const_mul ⟪v y, v x⟫_ℂ
    rw [TimeGroup.scale_one, Complex.ofReal_one, mul_one] at j
    refine j.congr fun n => ?_
    rw [(a n).gr, h.gram_eq c _ (t.ok n) (t.pos n),
      h.facts.slot_gram_score r.shift_eq _ (t.ok n) (t.pos n),
      Complex.ofReal_div, mul_div_assoc]

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
