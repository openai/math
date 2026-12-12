module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.FunctionField
public import OAI.NumberTheory.Vojta.Geometry.Height.WeilProperties
public import OAI.NumberTheory.Vojta.Geometry.Counting.TruncatedCount
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

/-!
# Upper bound for adelic height by discriminant plus truncated counting

Given equipped frame atlas, specializing along a generic sequence of
points, with the number field arithmetic Jacobian theorem (`BoundedDegreeJacobianBound`).
-/

public section
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge


private lemma move_or_fix {I β : Type} (u : Ultrafilter I) (g : I → β) :
    Tendsto g u cofinite ∨ ∃ b, ∀ᶠ i in u, g i = b := by
  rcases (u.map g).le_cofinite_or_eq_pure with h|⟨b, hb⟩
  · left; exact h
  right
  have : {b} ∈ u.map g := by rw [hb]; exact rfl
  exact ⟨b, this⟩

private def maxCharge : Option Nat.Primes → ℝ
  | none => 0
  | some p => Real.log p.val

section
variable {E : Type} [Field E] [NumberField E]

private lemma step_le (v : Place E) : step v ≤ maxCharge v.base := by
  cases v with
  | inf _ => exact le_rfl
  | fin w =>
    refine div_le_self ?_ (by exact_mod_cast w.e_pos)
    exact Real.log_nonneg (by exact_mod_cast w.resPrime.prop.one_lt.le)

end

variable {k : Type} [Field k] [NumberField k]
  {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp k} {D : Set X} {L : X.Line}
  {I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {x : ∀ i, X.pt (F i)} {u : Ultrafilter I}
  {v : ∀ i, Place (F i)} {c : X}

private lemma unit_moving
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hc : IsCenter u x v c) (hv : Tendsto (fun i => (v i).base) u cofinite)
    {a : X.Fn} (ha : UnitAt c a) :
    ∀ᶠ i in u, (v i).abv (eval x a i) = 1 := by
  obtain ⟨s, hs, hs'⟩ := ha
  obtain ⟨A, hA⟩ := hc.upper hs
  obtain ⟨B, hB⟩ := (hc.unit_iff hs).mp (Pi.isUnit_iff.mp s.isUnit _)
  have ev (P : PlaceBound) : ∀ᶠ i in u, P (v i).base = 0 :=
    hv.eventually P.hasFiniteSupport
  have hg := (hs.eventually.filter_mono (genericPoint_specializes _)).self_of_nhds
  filter_upwards [hA, hB, ev A, ev B, eval_eq hx hg hs'] with i hA hB ha hb he
  rw [ha, Real.exp_zero] at hA
  rw [hb, neg_zero, Real.exp_zero] at hB
  rw [he]
  exact hA.antisymm hB

private lemma penalty_le_localCount (C : CountSpec) (M : ReductionModel π) (hD : IsClosed D)
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hc : IsCenter u x v c) {n : ℕ} (f : Fin n → X.Fn)
    (hf : c ∉ D → ∀ j, UnitAt c (f j)) :
    ∃ P : PlaceBound, ∀ᶠ i in u,
      penalty (v i) (fun j => eval x (f j) i) ≤ M.localCount D (x i) (v i) + P (v i).base := by
  rcases move_or_fix u (fun i => (v i).base) with hv|⟨b, hb⟩
  · refine ⟨0, ?_⟩
    simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero]
    by_cases h : c ∈ D
    · filter_upwards [C.center M hD hc hv] with i hi
      apply (penalty_le ..).trans
      cases he : v i with
      | inf _ => exact le_rfl
      | fin w =>
        rw [ReductionModel.localCount, ite_eq_left ((hi _ he).mpr h)]
        exact (step_eq_log w).le
    · filter_upwards [eventually_all.mpr (fun j => unit_moving hx hc hv (hf h j))] with i hi
      rw [penalty, ite_eq_left hi]
      apply M.localCount_nonneg
  · refine ⟨Finsupp.single b (maxCharge b), ?_⟩
    filter_upwards [hb] with i hi
    refine (penalty_le ..).trans ((step_le _).trans ?_)
    rw [hi, Finsupp.single_eq_same]
    exact le_add_of_nonneg_left (M.localCount_nonneg ..)

private lemma eventually_forall {I : Type} {u : Filter I} {G : I → Type} [∀ i, Nonempty (G i)]
    {p : ∀ i, G i → Prop} (h : ∀ g : ∀ i, G i, ∀ᶠ i in u, p i (g i)) :
    ∀ᶠ i in u, ∀ z, p i z := by
  classical
  have : ∀ i, ∃ z, p i z → ∀ z, p i z := by
    intro i
    by_cases h : ∀ z, p i z
    · exact ⟨Classical.ofNonempty, fun _ => h⟩
    · obtain ⟨z, hz⟩ := not_forall.mp h
      exact ⟨z, fun e => (hz e).elim⟩
  choose g hg using this
  exact (h g).mono (hg ·)

private lemma rearrange {price ref frm jac pen count P B A : ℝ} (h : |price - frm| ≤ B)
    (r : frm = ref + jac) (a : pen ≤ count + A) (t : B + A ≤ P) :
    price - ref - count - P ≤ jac - pen := by
  linarith [(abs_le.mp h).2]

section
variable [CharZero X.Fn] (T : Atlas L D)

private def jacobian (a : T.A) : X.Fn := T.b.det (fun j => dlog ℚ (T.f a j))

private lemma det_frame
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (v : ∀ i, Place (F i)) (a : T.A) :
    ∀ᶠ i in u, Real.log ((v i).abv ((x i).eval (T.frame a))) =
      Real.log ((v i).abv ((x i).eval T.refFrame)) +
        Real.log ((v i).abv (eval x (jacobian T a) i)) := by
  filter_upwards [eval_eq hx (f := jacobian T a) (T.ratio a).1 (T.ratio a).2] with i he
  have hn (s : X.Rawˣ) : (v i).abv ((x i).eval s) ≠ 0 :=
    ((v i).abv.pos ((s.isUnit.map _).ne_zero)).ne'
  rw [he, ← Real.log_mul (hn _) ?_,
    ← map_mul, ← map_mul, Units.mul_inv_cancel_left]
  exact hn (T.refFrame⁻¹ * T.frame a)

private lemma local_upper (S : CenterSpec) (C : CountSpec) [IsProper π]
    (M : ReductionModel π) (hD : IsClosed D) (m : HeightMetric L)
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    {P : I → PlaceBound} (hP : Tendsto P u atTop) :
    ∀ᶠ i in u, ∀ v : Place (F i), ∃ a : T.A,
      m.price (x i) v - Real.log (v.abv ((x i).eval T.refFrame)) -
        M.localCount D (x i) v - P i v.base ≤
      Real.log (v.abv (eval x (jacobian T a) i)) - penalty v (fun j => eval x (T.f a j) i) := by
  have (i : I) : Nonempty (Place (F i)) := ⟨.inf Classical.ofNonempty⟩
  apply eventually_forall
  intro v
  obtain ⟨c, hc⟩ := S.exists_center π u x v
  obtain ⟨a, ha, hf⟩ := T.cover c
  obtain ⟨B, hB⟩ := m.frame hc ha (Pi.isUnit_iff.mp (T.frame a).isUnit _)
  obtain ⟨A, hA⟩ := penalty_le_localCount C M hD hx hc _ hf
  filter_upwards [hB, det_frame T hx v a, hA, hP.eventually (eventually_ge_atTop (B+A))]
    with i hb he ha hp
  exact ⟨a, rearrange hb he ha (hp _)⟩
end

open Function

private lemma local_sum {E : Type} [Field E] [NumberField E] (P : PlaceBound)
    {p c j : Place E → ℝ} (hp : HasFiniteSupport p) (hc : HasFiniteSupport c)
    (hj : ∀ᶠ v in cofinite, j v ≤ 0) (r : E)
    (h : ∀ v : Place E, p v - Real.log (v.abv r) - c v - P v.base ≤ j v) :
    (∑ᶠ v, Place.weight v * p v) ≤
     (∑ᶠ v, Place.weight v * j v) + (∑ᶠ v, Place.weight v * c v) + (∑ᶠ b, P b) := by
  let r' (v : Place E) := Real.log (v.abv r)
  have hr : HasFiniteSupport r' := Place.hasFiniteSupport_log r
  have hP := Place.hasFiniteSupport_base (K := E) P.hasFiniteSupport
  have hj : HasFiniteSupport j := by
    have h0 : ∀ᶠ v in cofinite, p v - r' v - c v - P v.base = 0 :=
      ((hp.sub hr).sub hc).sub hP
    exact eventually_cofinite.mp (show ∀ᶠ v in cofinite, j v = 0 from
      (hj.and h0).mono fun v hv => hv.1.antisymm (hv.2 ▸ h v))
  rw [← Place.weighted_base E P.hasFiniteSupport, add_right_comm, ← sub_le_iff_le_add,
    ← sub_le_iff_le_add]

  have sums {g : Place E → ℝ} (hg : HasFiniteSupport g) :=
    hasSum_finsum (hg.mul_right Place.weight)
  have hd : HasSum (fun v => Place.weight v * p v - v.weight * r' v)
      (∑ᶠ v, Place.weight v * p v) := by
    simpa only [r', Pi.mul_apply, Place.product_formula, sub_zero] using (sums hp).sub (sums hr)
  refine hasSum_le (fun v => ?_) ((hd.sub (sums hc)).sub (sums hP)) (sums hj)
  simpa only [Pi.mul_apply, mul_sub, r'] using mul_le_mul_of_nonneg_left (h v) v.weight_pos.le

/-- Asymptotic upper bound on metric height along a generic ultrafilter,
normalizing by a scale dominating function-value heights. -/
lemma upper (S : HeightSpec) (C : CountSpec) (jt : BoundedDegreeJacobianBound) [IsProper π]
    [CharZero X.Fn] [Algebra.EssFiniteType ℚ X.Fn]
    (M : ReductionModel π) (hD : IsClosed D) (m : HeightMetric L) (T : Atlas L D)
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (ho : ∀ᶠ i in u, (x i).support ∉ D)
    (hd : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r)
    {H : I → ℝ} (hH : Tendsto H u atTop)
    (hh : ∀ a : X.Fn, ∃ c : ℝ, ∀ᶠ i in u, height (eval x a i) ≤ c * H i)
    {P : I → PlaceBound} (hP : Tendsto P u atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in u, m.height (x i) ≤
      logDiscr (F i) + δ * H i + M.count D (x i) + (∑ᶠ b, P i b) := by
  have ev : IsEval u (eval x) := ⟨eval_zero hx, eval_one hx, eval_add hx, eval_mul hx⟩
  filter_upwards [ho, local_upper T S.toCenterSpec C M hD m hx hP,
      jt ev hd hH hh T.b T.f T.nonzero (jacobian T) (fun _ => rfl) T.det_ne_zero hδ]
    with i hi loc jac
  choose sel hsel using loc
  rw [M.count_eq_mean]
  refine le_trans ?_ (add_le_add_left (add_le_add_left (jac sel) _) _)

  refine local_sum _ (S.finite_price m _) (C.finite_local M hD _ hi) ?_ _ hsel
  have h0 (a) : ∀ᶠ v in cofinite,
      Real.log (Place.abv v (eval x (jacobian T a) i)) = 0 := Place.hasFiniteSupport_log _
  filter_upwards [eventually_all.mpr h0] with v hv
  exact sub_nonpos.mpr ((hv _).trans_le (penalty_nonneg ..))

lemma generic_avoid {Z : Set X} (hc : IsClosed Z) (hn : Z ≠ Set.univ) :
    genericPoint X ∉ Z :=
  fun h => hn <| (Set.subset_univ _).antisymm (((genericPoint_spec X).mem_closed_set_iff hc).mp h)

private lemma asymptotic_bound
    (S : HeightSpec) (C : CountSpec) (jt : BoundedDegreeJacobianBound) [IsProper π]
    [CharZero X.Fn] [Algebra.EssFiniteType ℚ X.Fn]
    (M : ReductionModel π) (hD : IsClosed D) (hg : genericPoint X ∉ D)
    (m : HeightMetric L) (T : Atlas L D)
    {A : X.Line} (b : Big A) {hA : X → ℝ} (w : IsWeil A hA)
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hd : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r)
    {P : I → PlaceBound} (hP : Tendsto P u atTop)
    {t : I → ℝ} (ht : Tendsto t u atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, m.height (x i) ≤
      logDiscr (F i) + ε * (hA (x i).support + t i) + M.count D (x i) + ∑ᶠ b, P i b := by
  have avoid (Z : Set X) (hc : IsClosed Z) (hn : genericPoint X ∉ Z) :
      ∀ᶠ i in u, (x i).support ∉ Z :=
    hx.eventually (hc.isOpen_compl.mem_nhds hn)

  have hH : Tendsto (fun i => hA (x i).support + t i) u atTop := by
    obtain ⟨Z, hc, hn, c, lo⟩ := S.lower_big π w b
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ c ht)
    filter_upwards [avoid Z hc (generic_avoid hc hn)] with i hi
    exact add_le_add_left (lo _ hi) _
  refine upper S C jt M hD m T hx (avoid D hD hg) hd hH ?_ hP hε
  intro a
  obtain ⟨Z, hc, hn, n, hpos, c, est⟩ := S.eval_big π w b (genRepr_reg a)
  refine ⟨n, ?_⟩
  filter_upwards [avoid Z hc (generic_avoid hc hn),
      ht.eventually (eventually_ge_atTop (c/n))] with i hi hit
  rw [mul_add]
  exact (est _ hi).trans (add_le_add_right ((div_le_iff₀' (by positivity)).mp hit) _)

open TopologicalSpace

/-- Conclusion in open form. The field-degree bound is absolute here. -/
@[expose] def Bound (M : ReductionModel π) (D : Set X) (hL hA : X → ℝ) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ U : X.Opens, genericPoint X ∈ U ∧ (U : Set X) ⊆ Dᶜ ∧
    ∃ c : ℝ, ∀ {E : Type} [Field E] [NumberField E] (y : X.pt E),
      y.support ∈ U → Module.finrank ℚ E ≤ r →
      hL y.support ≤ logDiscr E + M.count D y + ε * hA y.support + c

private lemma absorb {m l A t d ε count p c : ℝ}
    (h : m ≤ d + ε * (A + t) + count + p) (hl : |l - m| ≤ c) :
    l ≤ d + count + ε * A + (ε * t + p + c) := by linarith [(abs_le.mp hl).2]

theorem bound_of_atlas (S : HeightSpec) (C : CountSpec) (jt : BoundedDegreeJacobianBound) [IsProper π]
    [CharZero X.Fn] [Algebra.EssFiniteType ℚ X.Fn]
    (M : ReductionModel π) (hD : IsClosed D) (hg : genericPoint X ∉ D)
    (T : Atlas L D)
    {A : X.Line} (b : Big A) {hL hA : X → ℝ}
    (wL : IsWeil L hL) (wA : IsWeil A hA)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) : Bound M D hL hA r ε := by
  unfold Bound
  by_contra! bad

  obtain ⟨m, c, hm⟩ := wL
  -- Generic counterexample with independently selectable additive margins.
  let J := @OpenNhds X.toTopCat (genericPoint X) × PlaceBound × ℝ
  let U (i : J) : X.Opens := i.1.1 ⊓ ⟨Dᶜ, hD.isOpen_compl⟩
  let P (i : J) := i.2.1
  let t (i : J) := i.2.2
  choose F field nf y mem deg gap using fun i =>
    bad (U i) ⟨i.1.2, hg⟩ (fun _ h => h.2)
      (ε * t i + (∑ᶠ b, P i b) + c)
  let prodF : Filter J := atBot ×ˢ (atTop ×ˢ atTop)
  let p := Ultrafilter.of prodF
  have tend : Tendsto (fun i : J => i) p prodF := tendsto_id'.mpr (Ultrafilter.of_le prodF)
  have gen : Tendsto (fun i => (y i).support) p (𝓝 (genericPoint X)) := by
    intro Z hz
    change ∀ᶠ i in p, (y i).support ∈ Z
    obtain ⟨W, hw, ho, hwg⟩ := mem_nhds_iff.mp hz
    filter_upwards [tend.fst.eventually (eventually_le_atBot ⟨⟨W, ho⟩, hwg⟩)]
      with i hi using hw (hi (mem i).1)
  have pp : Tendsto P p atTop := tend.snd.fst
  have tt : Tendsto t p atTop := tend.snd.snd
  obtain ⟨i, hi⟩ :=
    (asymptotic_bound S C jt M hD hg m T b wA gen ⟨r, deg⟩ pp tt hε).exists
  exact (gap i).not_ge (absorb hi (hm _))

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
