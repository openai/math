module

public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.ClassificationStatement
public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.PoleFiltration
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.SourceFields

/-!
# Facts about a cubic chart

From just the equation and pole conditions:

* upgrade to cubic data (including generation, the involution, and lifting of affine points);
* affine coordinates separate points;
* no function has a single simple pole at the origin.

Thus one can work with the affine equation and a single place at infinity.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

local notation "C" => algebraMap K F

namespace CubicChart

open scoped IntermediateField
variable [DivisorTheory] [IsCurve F] {O P Q : Place F} (s : CubicChart O)

public lemma leading_x : Leading O 2 s.x := .of_poles s.poles_x (by decide)

public lemma leading_y : Leading O 3 s.y := .of_poles s.poles_y (by decide)

private lemma gen : K⟮s.x, s.y⟯ = ⊤ := by
  apply generates_of_coprime
  rw [s.leading_x.rank (by decide), s.leading_y.rank (by decide)]
  decide

private lemma fix_pair (σ : F ≃ₐ[K] F) (x : σ s.x = s.x) (y : σ s.y = s.y) :
    ∀ z, σ z = z :=
  fixed_of_adjoin s.gen σ (by simpa using And.intro x y)

private def swap : F ≃ₐ[K] F :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose

private lemma swap_x : s.swap s.x = s.x :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose_spec.1

private lemma swap_ne : ¬ ∀ z, s.swap z = z :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose_spec.2

private lemma swap_y : s.swap s.y = -s.y := by
  have e : (s.swap s.y)^2 = s.y^2 := by
    rw [← map_pow, s.equation]
    simp [s.swap_x]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
    (fun h => s.swap_ne (s.fix_pair _ s.swap_x h))

private lemma invol : Function.Involutive s.swap :=
  s.fix_pair (s.swap.trans s.swap)
    (by rw [AlgEquiv.trans_apply, swap_x, swap_x])
    (by rw [AlgEquiv.trans_apply, swap_y, map_neg, swap_y, neg_neg])

private abbrev opp : Place F ≃ Place F := placeEquiv s.swap

private lemma opp_O : s.opp O = O := by
  apply s.leading_x.unique_pole
  unfold opp
  rw [placeEquiv_ord, swap_x, s.leading_x.ord]
  decide

private lemma opp_aff (p : P ≠ O) : s.opp P ≠ O :=
  fun e => p (s.opp.injective (e.trans s.opp_O.symm))

private lemma res_opp_x : (s.opp P).res s.x = P.res s.x := by
  rw [opp, placeEquiv_res, swap_x]

private lemma res_opp_y : (s.opp P).res s.y = -P.res s.y := by
  rw [opp, placeEquiv_res, swap_y, P.res_neg]

public lemma res_equation (p : P ≠ O) :
    (P.res s.y)^2 = (P.res s.x)^3 + s.a * P.res s.x + s.b := by
  have hx := s.leading_x.reg p
  have hx3 := P.reg_pow hx 3
  have ha := P.reg_algebraMap s.a
  have hax := P.reg_mul ha hx
  rw [← P.res_pow, s.equation, P.res_add (P.reg_add hx3 hax) (P.reg_algebraMap _),
    P.res_add hx3 hax, P.res_pow, P.res_mul ha hx, P.res_algebraMap, P.res_algebraMap]

public lemma exists_res (u v : K) (h : v^2 = u^3 + s.a*u + s.b) :
    ∃ P : Place F, P ≠ O ∧ P.res s.x = u ∧ P.res s.y = v := by
  obtain ⟨P, p, rfl⟩ := s.leading_x.exists_res (by decide) u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (s.res_equation p).symm) with rfl | rfl
  · exact ⟨P, p, rfl, rfl⟩
  · exact ⟨_, s.opp_aff p, s.res_opp_x, s.res_opp_y⟩

public lemma simple_root (p : P ≠ O) (hy : P.res s.y = 0) :
    3*(P.res s.x)^2 + s.a ≠ 0 := by
  intro e
  apply s.smooth
  have eq := s.res_equation p
  rw [hy] at eq
  have a : s.a = -3*(P.res s.x)^2 := by linear_combination e
  rw [a] at eq
  have b : s.b = 2*(P.res s.x)^3 := by linear_combination -eq
  rw [a, b]
  ring

private lemma ram_order (p : P ≠ O) (hy : P.res s.y = 0) :
    P.ord (s.x - C (P.res s.x)) = 2 * P.ord s.y := by
  let u := P.res s.x
  have root : 0 = u^3 + s.a*u + s.b := by
    simpa [hy] using s.res_equation p
  let f := s.x^2 + C u * s.x + C (u^2 + s.a)
  have factor : s.y^2 = (s.x - C u)*f := by
    have r := congrArg C root
    unfold f
    rw [s.equation]
    simp only [map_zero, map_add, map_pow, map_mul] at r ⊢
    linear_combination -r
  have hx := s.leading_x.reg p
  have hx2 := P.reg_pow hx 2
  have hu := P.reg_algebraMap u
  have hux := P.reg_mul hu hx
  have val : P.res f = 3*(P.res s.x)^2 + s.a := by
    unfold f
    rw [P.res_add (P.reg_add hx2 hux) (P.reg_algebraMap _), P.res_add hx2 hux,
      P.res_pow, P.res_mul hu hx, P.res_algebraMap, P.res_algebraMap]
    unfold u
    ring
  obtain ⟨f0, of0⟩ := P.res_ne_zero_iff.mp (val.symm ▸ s.simple_root p hy : P.res f ≠ 0)
  have ord := congrArg P.ord factor
  rw [P.ord_pow, P.ord_mul (s.leading_x.shift u (by decide)).ne f0, of0, add_zero] at ord
  exact ord.symm

private lemma ram_lower (p : P ≠ O) (hy : P.res s.y = 0) :
    2 ≤ P.ord (s.x - C (P.res s.x)) := by
  have pos := s.leading_x.pos_of_res (by decide) p rfl
  have eq := s.ram_order p hy
  omega

private lemma opp_fixed (p : P ≠ O) (hy : P.res s.y = 0) :
    s.opp P = P ∧ P.ord s.y = 1 := by
  have t := s.leading_x.shift (P.res s.x) (by decide)
  have sat := t.exhaust (by decide) (s.ram_lower p hy)
  constructor
  · exact sat.unique_pole (by
      rw [Place.ord_inv, neg_neg_iff_pos]
      exact s.leading_x.pos_of_res (by decide) (s.opp_aff p) s.res_opp_x)
  · have ord := sat.ord
    rw [P.ord_inv, s.ram_order p hy] at ord
    omega

private lemma y_zero (hy : (s.opp P).res s.y = P.res s.y) : P.res s.y = 0 := by
  rw [s.res_opp_y] at hy
  linear_combination -hy/2

open Finsupp (single)

private lemma zeros (p : P ≠ O) :
    poles (s.x - C (P.res s.x))⁻¹ = single P 1 + single (s.opp P) 1 := by
  classical
  symm
  apply eq_of_le_of_deg_eq
  · intro R
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, poles_apply,
      Place.ord_inv, neg_neg]
    split_ifs with h1 h2 h2
    · subst R
      exact (s.ram_lower p (s.y_zero (by rw [h2]))).trans (le_max_left _ _)
    · subst R
      have := s.leading_x.pos_of_res (by decide) p rfl
      omega
    · subst R
      have := s.leading_x.pos_of_res (by decide) (s.opp_aff p) s.res_opp_x
      omega
    · rw [add_zero]
      exact le_max_right _ _
  · rw [map_add, deg_single, deg_single, deg_poles, fdeg_inv,
      (s.leading_x.shift _ (by decide)).degree]
    decide

public lemma res_injective (p : P ≠ O) (q : Q ≠ O)
    (x : P.res s.x = Q.res s.x) (y : P.res s.y = Q.res s.y) : P = Q := by
  by_cases ne : P = Q
  · exact ne
  by_cases e : P = s.opp Q
  · subst P
    exact (s.opp_fixed q (s.y_zero y)).1
  have val : 0 < poles (s.x - C (Q.res s.x))⁻¹ P := by
    rw [poles_apply_pos, Place.ord_inv, neg_neg_iff_pos]
    exact s.leading_x.pos_of_res (by decide) p x
  rw [s.zeros q, Finsupp.add_apply, Finsupp.single_eq_of_ne ne,
    Finsupp.single_eq_of_ne e, add_zero] at val
  exact absurd val (lt_irrefl _)

/-- Upgrade to full data as needed for the necessity proof. -/
public def upgrade : CubicData O where
  toCubicChart := s
  generate := s.gen
  lift := s.exists_res
  σ := s.swap
  σx := s.swap_x
  σy := s.swap_y
  σ_involutive := s.invol
  div_x P Q p e := by
    rw [show Q = s.opp P from Place.ext e, ← s.zeros p, poles_inv, poles_sub_C,
      s.poles_x, add_sub_cancel_left]

include s in
/-- There is no function with a single simple pole at O.

If t were such, all zeros of y (which are simple) would also be zeros of
σ(t)−t, yet the latter has at worst a simple pole at O rather than triple.
-/
public lemma no_simple {t : F} : ¬ Leading O 1 t := by
  intro ht
  have gen : K⟮t⟯ = ⊤ :=
    (fdeg_eq_one_iff (ht.nonconstant (by decide))).mp ht.degree
  have sf : Below O 1 (s.swap t) := by
    refine ⟨?_, fun p => ht.reg (s.opp_aff p)⟩
    change _ ≤ (s.opp O).ord t
    rw [s.opp_O, ht.ord]
  have sub := sf.sub ht.toBelow
  have ne : s.swap t - t ≠ 0 :=
    sub_ne_zero.mpr fun e => s.swap_ne (fixed_of_adjoin gen s.swap (by simpa))
  have lt : O.ord s.y < O.ord (s.swap t - t) := by
    rw [s.leading_y.ord]
    exact lt_of_lt_of_le (by decide) sub.bound
  have le : divs s.y ≤ divs (s.swap t - t) := by
    intro P
    rw [divs_apply, divs_apply]
    by_cases p : P = O
    · rw [p]; exact lt.le
    by_cases y : P.res s.y = 0
    · obtain ⟨e, ord⟩ := s.opp_fixed p y
      have z : P.res (s.swap t - t) = 0 := by
        rw [P.res_sub (sf.reg p) (ht.reg p), sub_eq_zero, ← placeEquiv_res]
        change (s.opp P).res _ = _
        rw [e]
      rw [P.res_eq_zero_iff (sub.reg p), P.van_iff ne] at z
      omega
    · rw [(P.res_ne_zero_iff.mp y).2]
      exact sub.reg p
  have eq := eq_of_le_of_deg_eq le (by simp)
  rw [← divs_apply, eq, divs_apply] at lt
  exact lt_irrefl _ lt

end CubicChart

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
