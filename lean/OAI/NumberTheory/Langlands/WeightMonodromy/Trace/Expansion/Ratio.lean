module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Expansion

/-!
# Isolating multiplicity ratios by virtual rank tests
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open _root_.Filter

noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

namespace Expansion

variable (c : Expansion X)

def ratio (i : c.I) : ℚ := c.mult i / c.wt i

/-- Coefficients of a virtual expansion, vanishing exactly on a specified ratio. -/
def cutoff (r : ℚ) (i : c.I) : ℚ := r.den * c.mult i - r.num * c.wt i

theorem cutoff_eq_zero_iff (r : ℚ) (i : c.I) :
    c.cutoff r i = 0 ↔ c.ratio i = r := by
  have hd : (c.wt i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c.wt_pos i).ne'
  have hr : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  rw [cutoff, sub_eq_zero, mul_comm]
  conv_rhs => rw [ratio]; rhs; rw [← r.num_div_den]
  rw [div_eq_div_iff hd hr]

theorem char_cutoff (r : ℚ) (g) :
    (c.chorus (c.cutoff r)).char g = r.den * X.char g - r.num * c.support.char g := by
  rw [char_chorus, c.char, char_support, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cutoff
  push_cast
  ring

section

variable (ι) (v : FinPlace F) (f : Polynomial (AlgClosure ℚ))

theorem rank_cutoff (r : ℚ) :
    (c.chorus (c.cutoff r)).rank ι v f =
      ∑ i, if c.ratio i = r then 0 else c.wt i * c.test ι v f i := by
  rw [rank, ← c.sum_supp (c.cutoff r) _ (by
    intro i hi
    rw [ite_eq_left ((c.cutoff_eq_zero_iff _ _).mp hi)])]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (ite_eq_right (mt (c.cutoff_eq_zero_iff r i).mpr i.property)).symm

theorem rank_diff (r : ℚ) :
    ((c.chorus c.mult).rank ι v f : ℚ) - (c.chorus (c.cutoff r)).rank ι v f =
      ∑ i, if c.ratio i = r then (c.wt i : ℚ) * c.test ι v f i else 0 := by
  rw [rank_mult, testRank_support, rank_cutoff, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

theorem rank_sum (S : Finset ℚ) (hS : ∀ i, c.ratio i ∈ S) :
    (X.testRank v.aFrob (f.map ι) : ℚ) =
      ∑ r ∈ S, r * (((c.chorus c.mult).rank ι v f : ℚ) -
          (c.chorus (c.cutoff r)).rank ι v f) := by
  simp_rw [rank_diff, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, c.testRank, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (hS i), ← mul_assoc, ratio,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (c.wt_pos i).ne'), Nat.cast_mul, mult]

end

variable (d : Expansion Y)

theorem testRank_eq {v : FinPlace F} {f : Polynomial (AlgClosure ℚ)}
    (h : (c.chorus c.mult).rank ι v f = (d.chorus d.mult).rank ι' v f)
    (hr : ∀ r, (c.chorus (c.cutoff r)).rank ι v f = (d.chorus (d.cutoff r)).rank ι' v f) :
    X.testRank v.aFrob (f.map ι) = Y.testRank v.aFrob (f.map ι') := by
  apply Nat.cast_injective (R := ℚ)
  let S := Finset.univ.image c.ratio ∪ Finset.univ.image d.ratio
  rw [c.rank_sum ι v f S
      (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
    d.rank_sum ι' v f S
      (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
  simp_rw [h, hr]

end Expansion

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
