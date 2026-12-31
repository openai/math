module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Dial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight.Echo

/-!
# Uniform listening band
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith Set Filter TimeGroup Topology
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}
variable {C : B.R.N}

variable (p : Dial B D C)

/-- Distinguishes two regions in the compact group. -/
structure Radio (hi lo : Set G) (a : ℝ) : Prop where
  pos : 0 < a
  bound : 4 * a ≤ 1
  high (k) : k ∈ hi → 3 * a ≤ p.bar k
  low (k) : k ∈ lo → p.bar k ≤ a / 2

open Dial Polarize

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {p} {hi lo : Set G} {a : ℝ}

/-- Peaks with width and duration room. -/
def BandPass (hi lo : Set G) (a : ℝ) (p : Dial B D C) (v : Sight B.P D) (M η : ℝ) : Prop :=
  ∀ x u : Multiplicative ℝ, ∀ z : TimeGroup G, |z.1.toAdd - x.toAdd| < η →
    ∀ d : ℝ, 0 < d → M * d ≤ Real.exp u.toAdd * scale z →
      (z.2 ∈ hi → Peak (v.curves d z (p.seed x u).expr []) (2*a) 1) ∧
      (z.2 ∈ lo → Peak (v.curves d z (p.seed x u).expr []) a 0)

theorem Radio.band [GermExactAPI] [TangentAPI] [SlopeTensor B.R]
    {v : Sight B.P D} (hc : (B.R.ofN C).rank = 1)
    (hd : IsCover B D) (sync : Sync D v.γ v.θ) (h : Radio p hi lo a) :
    ∃ M > 0, ∃ η > 0, BandPass hi lo a p v M η := by
  have := h.pos
  obtain ⟨c,hc',η,he,sm⟩ := p.hears hd sync (show 0 < a / 4 by positivity)
  refine ⟨2/c, by positivity, η, he, fun x u z hz d hd room => ?_⟩
  have room' : 2*d ≤ c * scale (tm u * z) := by
    rw [scale_mul]
    calc
      2*d = c * (2/c*d) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left room hc'.le
  constructor
  · intro hi
    apply v.high _ _ hc hd
    have rd : d ≤ c * scale (tm u * z) := by linarith only [hd,room']
    nlinarith only [mul_le_mul_of_nonneg_left (h.high _ hi) hd.le,
      (abs_le.mp (sm x u z hz d hd rd)).2,
      (abs_le.mp (sm x u z hz _ (by positivity) room')).1,
      mul_pos hd h.pos]
  · intro lo
    apply v.low _ _ hc hd
    intro t ht le
    have rt : t ≤ c * scale (tm u * z) := by linarith only [hd,room',le]
    linarith only [(abs_le.mp (sm x u z hz t ht rt)).2, mul_pos ht h.pos,
      mul_le_mul_of_nonneg_left (h.low _ lo) ht.le]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
