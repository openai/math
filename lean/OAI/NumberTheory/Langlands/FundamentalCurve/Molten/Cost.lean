module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Brush
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Interpolates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Average increment bounded by cost differences
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open _root_.MeasureTheory ArithmeticIntersections Arith Profile

variable {R : Arith}

private theorem local_est {v : R.Place} (s : Specialization v) [s.Good]
    (d : ℝ) (A : R.Bundle) (X Y Z : A.Cut) (yx : Y ≤ Z) :
    let U := X ⊔ Y
    let V := s.sp (-d) 0 A
    (∫ e : v.Eval, e.overlap s d A X Z ∂v.law) -
      (∫ e : v.Eval, e.overlap s d A U Z ∂v.law) ≤
    width (-d) 0 * rk U - v.len (V X ⊔ V Y).obj := by
  intro U V
  have loc := v.isLocal_reduce (-d) 0 A.obj
  have eq : width (-d) 0 * rk U = v.len (V U).obj :=
    (Specialization.Good.len_sp' ..).symm
  unfold Place.Eval.overlap
  rw [integral_sub (v.integrable_len _) (v.integrable_len _),
      integral_sub (v.integrable_len _) (v.integrable_len _), sub_sub_sub_cancel_left,
      eq, ← v.integral_len (loc.of_monic (Sb.incl_monic _)), ← v.integral_len (loc.of_monic (Sb.incl_monic _)),
      ← integral_sub (v.integrable_len _) (v.integrable_len _),
      ← integral_sub (v.integrable_len _) (v.integrable_len _)]
  refine integral_mono ((v.integrable_len _).sub (v.integrable_len _))
    ((v.integrable_len _).sub (v.integrable_len _)) ?_
  have m : Monotone V := s.sp_mono _ _ _
  intro e
  have key : e.gap (V U) (V X ⊔ V Z) ≤ e.gap (V U) (V X ⊔ V Y) :=
    e.gap_mono loc le_rfl (sup_le_sup_left (m yx) _)
  rw [e.gap_eq loc, e.gap_eq loc,
    sup_eq_left.mpr (sup_le (m le_sup_left) (m le_sup_right)),
    ← sup_assoc, sup_eq_left.mpr (m le_sup_left)] at key
  exact key

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [LengthComplete R.G] {l : t.Label G} {p : Nat.Primes}
variable {w : ℝ}

/-- Intersections/shares for the pair in the increment estimate. -/
private theorem share (ht : t.Valid) (hl : l.Valid) (hi : l.Interpolates)
    (hw : 0 ≤ w) {a b c : Profile G}
    (dj : Disjoint (tsupport ((a+b : Profile G).toFun)) (tsupport c))
    (room : (a+b).mass + c.mass < w) :
    l.kernel w (a+b) ⊓ l.kernel w (a+c) = l.kernel w (a+b+c) ∧
    l.kernel w (a+b) ⊔ l.kernel w (a+c) = l.kernel w a := by
  have eq : (a+b) ⊔ (a+c) = a+b+c := by
    ext x
    by_cases h : c x = 0
    · simp [h]
    · have h' : (a+b) x = 0 := by
        by_contra k
        exact Set.disjoint_left.mp dj (subset_closure k) (subset_closure h)
      have h'' : a x = 0 := le_antisymm
        ((le_add_of_nonneg_right (b.nonneg x)).trans_eq h') (a.nonneg x)
      rw [sup_apply, add_apply a c, add_apply _ c, h', h'', zero_add]
      exact sup_of_le_right (c.nonneg x)
  have h := hl.kernel_laws ht hw
  have meet := (h.sup (a+b) (a+c)).symm
  rw [eq] at meet
  refine ⟨meet, eq_of_le_of_rk_ge
    (sup_le (h.anti le_self_add) (h.anti le_self_add)) ?_⟩
  have mod := rk_sup_add_rk_inf (l.kernel w (a+b)) (l.kernel w (a+c))
  have e : rk (l.kernel w a) + rk (l.kernel w (a+b+c)) =
      rk (l.kernel w (a+b)) + rk (l.kernel w (a+c)) := by
    rw [hi hw, hi hw, hi hw, hi hw]
    simp only [mass_add] at *
    rw [max_eq_left, max_eq_left, max_eq_left, max_eq_left]
    · ring
    all_goals linarith only [room,a.mass_nonneg,b.mass_nonneg,c.mass_nonneg]
  rw [meet, ← e] at mod
  exact (add_right_cancel mod).ge

theorem increment_le_cost [Excess R] (ht : t.Valid) (hl : l.Valid) (hi : l.Interpolates)
    (hp : p ∈ t.uses) (hw : 0 ≤ w) (d : ℝ)
    {a b c : Profile G}
    (dj : Disjoint (tsupport ((a+b : Profile G).toFun)) (tsupport c))
    (room : (a+b).mass + c.mass < w)
    (hx : (t.T w).Rational (l.kernel w (a+b))) (hy : (t.T w).Rational (l.kernel w (a+c))) :
    let charge := fun f => -((t.T w).d (l.kernel w f)).toReal / t.mult
    average l p w d (a+b) c - average l p w d a c ≤
      charge (a+c) + charge (a+b) - charge (a+b+c) - charge a := by
  have := ht.places.spec hp
  have budget := sum_weight_mul_excess_le (v := fun _ : Unit => P.place p)
    (fun _ _ ne => False.elim (ne (Subsingleton.elim ..)))
    (fun _ => P.spec p) {()} (fun _ => -d) (fun _ => 0) hx hy
  rw [Finset.sum_singleton, ht.places.weight hp, one_mul, Specialization.excess_eq] at budget
  have h := (local_est (P.spec p) d (t.T w) (l.kernel w (a+b)) (l.kernel w (a+c))
    (l.kernel w c) ((hl.kernel_laws ht hw).anti le_add_self)).trans budget
  obtain ⟨meet,join⟩ := share ht hl hi hw dj room
  rw [meet, join] at h
  dsimp only [average]
  rw [← sub_div, ← add_div, ← sub_div, ← sub_div, div_le_div_iff_of_pos_right ht.mult_pos]
  exact h.trans_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
