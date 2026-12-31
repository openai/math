module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade.Bill.BillKernel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Stage.StageTape
import OAI.NumberTheory.Langlands.ED.MixedChord
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.ED.Scalar.VHRank
import OAI.NumberTheory.Langlands.ED.BoxBasic
import OAI.NumberTheory.Langlands.ED.Upper.UpperPath
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeRates

/-! # The mixed-slot price in a test -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

open Width

private theorem degree_vanish {R : Arith} [R.Compatible] (A : R.B) (h : brank A = 0) :
    bdeg A = 0 :=
  (A : R.Bundle).avg_mul_rank.symm.trans (by change _ * brank A = _; rw [h,mul_zero])

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {d e : Type} [Fintype d] [Fintype e]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {V : HilbRep (TimeGroup G)}
variable {u : (d → ℂ) →ₗ[ℂ] V} {v : (e → ℂ) →ₗ[ℂ] V}
variable {F : Parade P L G d} {A : Diagram e R.B}

variable {ι : Type} [Fintype ι]
variable (x : ι → d → GaussRat) (y : ι → e → GaussRat)

private noncomputable def bonus (u : (d → ℂ) →ₗ[ℂ] V) (v : (e → ℂ) →ₗ[ℂ] V)
    (x : ι → d → GaussRat) (y : ι → e → GaussRat)
    (g : Profile G) : ℝ :=
  2 * ∑ i, ⟪g.mean V (u (GaussRat.toComplex ∘ x i)), v (GaussRat.toComplex ∘ y i)⟫_ℝ

namespace Stage

open CategoryTheory.Langlands

variable [SetupPricesAPI] [RatesAPI]
variable (h : Stage l m s V u v F A)
include h
variable {D : Set (Width d)} {w : ℝ}

variable [VH]

private theorem short {g : Profile G} (k : F.Broad l m s D w g) (hg : l.SlotOK 0 g) :
    F.Bill l m s D w A (rack x y) g (bonus u v x y g) := by
  let := k.setup.ambient
  have a : s.Family Set.univ (F.slot w g) := ⟨k.scalar, .univ, k.valid.slot w hg⟩
  have b := h.horizontal.family k.scalar
  let X := cross s.target (F.slot w g) A
  have box : IsBox s.target (tensorBi _) Set.univ Set.univ (F.slot w g) A X := a.isBox b
  refine ⟨_,k.short hg,X,box.mono k.upper.domain .univ (Set.subset_univ _) (Set.subset_univ _),?_⟩
  rcases g.mass_nonneg.eq_or_lt with eq|pos
  · have r := (k.rank k.zero).trans eq.symm
    have r' : brank (X (rack x y)) = 0 := by
      rw [a.brank_box (Set.mem_univ _) b box (Set.mem_univ _), corner_inl_rack,r,zero_mul]
    have zero : g.mean V = 0 := by
      rw [← Profile.mean_zero]
      apply Profile.mean_congr
      rw [← Profile.dist_eq_zero_iff, Profile.dist_zero_right, eq.symm]
    rw [degree_vanish _ r', degree_vanish _ r]
    simp [bonus,zero]
  have horiz := (h.parade.facts k.setup).horizontal w hg pos
  unfold X rack
  rw [VH.cross_degree k.scalar horiz h.horizontal]
  dsimp only
  rw [k.rank k.zero, h.degree_zero, h.rank, mul_zero, zero_add, mul_one, mul_one,
    mul_comm g.mass, mul_assoc, Finset.mul_sum _ _ g.mass, bonus]
  refine congrArg (fun z => _ + 2 * z) (Finset.sum_congr rfl fun i _ => ?_)
  exact h.pay w hg pos (x i) (y i)

private theorem full_bill {g : Profile G} (k : F.Broad l m s D w g) :
    F.Bill l m s D w A (rack x y) g (bonus u v x y g) := by
  refine k.bill h.horizontal h.rank
    (k.upper.joint_right_univ.mpr (by rw [corner_inl_rack]; exact k.zero)) _ ?_
    (fun f hf p => short x y h p hf)
  intro g g'
  simp only [bonus, Profile.mean_add, add_apply, inner_add_left,
    Finset.sum_add_distrib, mul_add]

public theorem bound [EvalSlopeAPI] [Arith.DeviationAPI]
    (setup : Fair l m) (hs : s.Valid) {f : Profile G}
    (hf : l.RegularLSC f) (hw : f.mass < w) :
    bdeg (s.prod (F.domain w) Set.univ (F.T w) A (∑ i, offBlock (x i) (y i))) ≤
      l.slotCost f + 2 * ∑ i, ⟪f.mean V (u (GaussRat.toComplex ∘ x i)),
        v (GaussRat.toComplex ∘ y i)⟫_ℝ := by
  have z : 0 ∈ F.domain (w - f.mass) := h.parade.score.zero_mem (sub_pos.mpr hw)
  have k : F.Broad l m s (F.domain (w - f.mass)) w f :=
    ⟨setup, hs, h.parade, h.parade.score.upper ⟨_,z⟩, z, hf.eligible, by
      intro W hp
      change 0 < w - f.mass + F.shift W at hp
      linarith⟩
  exact (full_bill x y h k).kernel h.horizontal (isScore_score _) h.firm hf.2
    (corner_inl_rack x y) (corner_inr_rack x y)

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
