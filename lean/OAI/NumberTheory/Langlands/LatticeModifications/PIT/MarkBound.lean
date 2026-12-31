module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Modulus
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost

/-!
# Uniform rank bound on marks

From `Positive.rank_bound`, since padded widths are still bounded.
Trim/gate hypotheses not crucial, not using Station.Adjusted.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}

theorem mark_bound (s : Station I) (x : Qty) :
    ∃ R, ∀ A m, Mark s x A m →
      ∀ᶠ i in s.U.f, TestWord s.F (s.K i) R (A i) (m i) := by
  let f := fun c => x c + s.pad + 1
  obtain ⟨R,d⟩ := (s.F.finite_toSet.image f).bddAbove
  refine ⟨(max 0 R : ℚ),fun A m h => ?_⟩
  have e : ∀ᶠ i in s.U.f, ∀ c ∈ s.F, (A i).width c ≤ f c :=
    (eventually_all_finset _).mpr fun c _ => h.width.upper c 1 zero_lt_one
  filter_upwards [h.width.le,h.width.current,e,h.allowed.valid,h.allowed.fits,h.marked]
    with i l k u v f ⟨m,n⟩
  refine ⟨⟨v,f,k,h.white.nonneg.trans l,?_⟩,m,n⟩
  intro c
  apply Rat.cast_le.mpr
  by_cases p : c ∈ s.F
  · exact le_max_of_le_right ((u c p).trans (d ⟨c,p,rfl⟩))
  rw [k c p]
  exact le_max_left ..

theorem rank_bound {vol} (p : Lamps M)
    (h : Positive s.U s.K s.F s.s M.book (fun i => (p i).cost) vol) (x : Qty) :
    ∃ c : ℝ, 0 < c ∧ ∀ A m, Mark s x A m → ∀ᶠ i in s.U.f,
      (M.bench i).rank (M.V i (A i)) / s.unit m i ≤ c := by
  obtain ⟨R,b⟩ := mark_bound s x
  obtain ⟨c,t,k⟩ := h.rank_bound R
  refine ⟨c,t,fun A m a => ?_⟩
  filter_upwards [b A m a,k] with i w z
  exact (div_le_iff₀ ((s.s i).unit_pos _)).mpr (z _ _ w)

theorem Foundation.rank_bound (h : Foundation s p) (x : Qty) :
    ∃ c : ℝ, 0 < c ∧ ∀ A m, Mark s x A m → ∀ᶠ i in s.U.f,
      (M.bench i).rank (M.V i (A i)) / s.unit m i ≤ c :=
  PIT.rank_bound p h.positive.choose_spec x

theorem Foundation.cost_bound (h : Foundation s p) (x : Qty) :
    ∃ c : ℝ, ∀ A m, Mark s x A m → ∀ᶠ i in s.U.f,
      (p i).ν ((p i).eval (M.V i (A i))) / s.unit m i ≤ c := by
  obtain ⟨r,t,b⟩ := h.rank_bound x
  obtain ⟨d,k⟩ := h.bound
  refine ⟨d*r,fun A m a => ?_⟩
  filter_upwards [k,b A m a] with i u e
  rw [(h.furnished i).ν_eval, mul_div_assoc]
  exact mul_le_mul_of_nonneg u e (h.furnished i).unit_pos.le t.le

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
