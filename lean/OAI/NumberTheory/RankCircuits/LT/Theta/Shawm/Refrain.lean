module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Bell

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open Auto GL2 MeasureTheory
open scoped ComplexOrder
variable (v : Spot K (some p))

open IsUltrametricDist

def reedBall (R : ℝ) : t.J v → ℂ := (Metric.closedBall 1 R).indicator 1

lemma reed_reedBall (R : ℝ) (h : 0 < R) : t.Reed v (t.reedBall v R) :=
  t.reed_ind v (isCompact_closedBall ..) (isOpen_closedBall _ h.ne')

variable [CFT.Post] (R : ℝ) (h : 0 < R)

@[no_expose] def shawm (h : 0 < R) : t.Note v where
  play := t.wail v (t.reedBall v R)
  cont := (t.reed_reedBall v R h).law.both.continuous
  integrable g := ((t.reed_reedBall v R h).wail g).integ
  play_diagA u g x := by rw [wail_diag]
  play_upper u g x := by rw [wail_up,chirp,div_mul_eq_mul_div]
  play_lower u g y := by
    have k := (t.reed_reedBall v R h).law.low u g y
    rw [mul_one,chirp,div_mul_eq_mul_div] at k
    exact k
  nonneg x := by rw [wail_one,reedBall,Set.indicator_apply]; split <;> simp
  pos := by simp [wail_one,reedBall,h.le]

lemma shawm_one {x : t.J v} :
    (t.shawm v R h).play 1 x ≠ 0 ↔ dist x 1 ≤ R := by
  unfold shawm
  simp [wail_one,reedBall,Set.indicator_apply]

lemma shawm_clang (e : R = 1) : (t.shawm v R h).play = t.clang v := by
  subst R
  change t.wail v (t.reedBall v 1) = t.wail v (t.bell v)
  rw [reedBall,bell]
  rw [show (Metric.closedBall (1 : t.J v) 1) = Metric.closedBall 0 1 from
    closedBall_eq_of_mem (by simp)]

lemma shawm_support {S : Set (GL2 v.F)} (k : IsCompact S) :
    ∃ C : Set (t.J v), IsCompact C ∧
      ∀ g ∈ S, ∀ x, (t.shawm v R h).play g x ≠ 0 → x ∈ C := by
  let F := (t.shawm v R h).play
  have law : t.Law v 1 F := (t.reed_reedBall v R h).law
  have := isCompact_iff_compactSpace.mp k
  have fin : (F '' S).Finite := by
    rw [← Set.range_domRestrict]
    exact (law.lc.comp_continuous continuous_subtype_val).range_finite
  refine ⟨_,fin.isCompact_biUnion (f:=tsupport) ?_, fun g hg x hx => ?_⟩
  · rintro _ ⟨g,-,rfl⟩; exact (law.reed g).supp
  · exact Set.mem_biUnion (Set.mem_image_of_mem F hg) (subset_tsupport (F g) hx)

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
