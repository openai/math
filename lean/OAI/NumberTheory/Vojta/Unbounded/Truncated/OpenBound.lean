module

public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import OAI.NumberTheory.Vojta.Unbounded.RamificationMean
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.AdelicUpperBound
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.AdelicUpperBound

/-!
# Open form of the upper bound

Given equipped frame atlas, apply the relative arithmetic Jacobian
theorem on a generic ultrafilter of points. Compare Main 4765ff
and its subspace result at full rank; here the subspace refinement is
not needed and we essentially follow the bounded-degree formalization
with the new Jacobian input.

We are still evaluating at a field E of bounded degree over F.
-/

public section
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge hiding Bound upper asymptotic_bound bound_of_atlas

namespace OAI.NumberTheory.Vojta.Unbounded.Truncated

variable {k : Type} [Field k] [NumberField k]
  {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp k} {D : Set X} {L : X.Line}

section

variable {I : Type} {F E : I → Type}
  [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra (F i) (E i)]
  {x : ∀ i, X.pt (E i)} {u : Ultrafilter I}

/-- Asymptotic upper bound on metric height along a generic ultrafilter,
normalizing by a scale dominating function-value heights. -/
lemma upper (S : HeightSpec) (C : CountSpec) (jt : RelativeJacobianBound) [IsProper π]
    [CharZero X.Fn] [Algebra.EssFiniteType ℚ X.Fn]
    (M : ReductionModel π) (hD : IsClosed D) (m : HeightMetric L) (T : Atlas L D)
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (ho : ∀ᶠ i in u, (x i).support ∉ D)
    (hd : ∃ r, ∀ i, Module.finrank (F i) (E i) ≤ r)
    {H : I → ℝ} (hH : Tendsto H u atTop) (hcheap : NegligibleFieldCost u H F)
    (hh : ∀ a : X.Fn, ∃ c : ℝ, ∀ᶠ i in u, height (eval x a i) ≤ c * H i)
    {P : I → PlaceBound} (hP : Tendsto P u atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in u, m.height (x i) ≤
      charge (F i) (E i) + δ * H i + M.count D (x i) + (∑ᶠ b, P i b) := by
  have ev : IsEval u (eval x) := ⟨eval_zero hx, eval_one hx, eval_add hx, eval_mul hx⟩
  filter_upwards [ho, local_upper T S.toCenterSpec C M hD m hx hP,
      jt ev hd hH hcheap hh T.b T.f T.nonzero (jacobian T) (fun _ => rfl) T.det_ne_zero hδ]
    with i hi loc jac
  choose sel hsel using loc
  rw [M.count_eq_mean]
  refine le_trans ?_ (add_le_add_left (add_le_add_left (jac sel) _) _)

  refine local_sum _ (S.finite_price m _) (C.finite_local M hD _ hi) ?_ _ hsel
  have h0 (a) : ∀ᶠ v in cofinite,
      Real.log (Place.abv v (eval x (jacobian T a) i)) = 0 := Place.hasFiniteSupport_log _
  filter_upwards [eventually_all.mpr h0] with v hv
  exact sub_nonpos.mpr ((hv _).trans_le (penalty_nonneg ..))

private lemma cheap_add_left {h t : I → ℝ} (ht : NegligibleFieldCost u t F) {c : ℝ}
    (hh : ∀ᶠ i in u, c ≤ h i) :
    NegligibleFieldCost u (fun i => h i + t i) F := by
  obtain ⟨r, hr, cheap⟩ := ht
  refine ⟨r, hr, fun C => ?_⟩
  filter_upwards [cheap (fun v => C v + |c|), hh] with i hi hi'
  have hl : |c| ≤ |c| * cost (r i) (F i) :=
    le_mul_of_one_le_right (abs_nonneg _) (one_le_cost _ (hr i).le)
  linarith [neg_abs_le c]

private lemma cheap_tendsto {t : I → ℝ} (ht : NegligibleFieldCost u t F) : Tendsto t u atTop := by
  obtain ⟨r, hr, cheap⟩ := ht
  refine tendsto_atTop.mpr fun c => ?_
  filter_upwards [cheap (fun _ => |c|)] with i hi
  refine (le_abs_self _).trans (LE.le.trans ?_ hi)
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_cost _ (hr i).le)

private lemma asymptotic_bound
    (S : HeightSpec) (C : CountSpec) (jt : RelativeJacobianBound) [IsProper π]
    [CharZero X.Fn] [Algebra.EssFiniteType ℚ X.Fn]
    (M : ReductionModel π) (hD : IsClosed D) (hg : genericPoint X ∉ D)
    (m : HeightMetric L) (T : Atlas L D)
    {A : X.Line} (b : Geometry.Big A) {hA : X → ℝ} (w : IsWeil A hA)
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hd : ∃ r, ∀ i, Module.finrank (F i) (E i) ≤ r)
    {P : I → PlaceBound} (hP : Tendsto P u atTop)
    {t : I → ℝ} (cheap : NegligibleFieldCost u t F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, m.height (x i) ≤
      charge (F i) (E i) + ε * (hA (x i).support + t i) + M.count D (x i) + ∑ᶠ b, P i b := by
  have avoid (Z : Set X) (hc : IsClosed Z) (hn : genericPoint X ∉ Z) :
      ∀ᶠ i in u, (x i).support ∉ Z :=
    hx.eventually (hc.isOpen_compl.mem_nhds hn)

  have hH : NegligibleFieldCost u (fun i => hA (x i).support + t i) F := by
    obtain ⟨Z, hc, hn, c, lo⟩ := S.lower_big π w b
    exact cheap_add_left cheap ((avoid Z hc (generic_avoid hc hn)).mono fun i hi => lo _ hi)
  have ht := cheap_tendsto cheap
  refine upper S C jt M hD m T hx (avoid D hD hg) hd (cheap_tendsto hH) hH ?_ hP hε
  intro a
  obtain ⟨Z, hc, hn, n, hpos, c, est⟩ := S.eval_big π w b (genRepr_reg a)
  refine ⟨n, ?_⟩
  filter_upwards [avoid Z hc (generic_avoid hc hn),
      ht.eventually (eventually_ge_atTop (c/n))] with i hi hit
  rw [mul_add]
  exact (est _ hi).trans (add_le_add_right ((div_le_iff₀' (by positivity)).mp hit) _)

end

open TopologicalSpace

/-- Conclusion in open form for evaluation fields of bounded relative degree. -/
@[expose] def Bound (M : ReductionModel π) (D : Set X) (hL hA : X → ℝ) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ U : X.Opens, genericPoint X ∈ U ∧ (U : Set X) ⊆ Dᶜ ∧
    ∀ u : ℝ, 0 < u → ∃ c : ℝ,
    ∀ (F : Type) [Field F] [NumberField F]
      {E : Type} [Field E] [NumberField E] [Algebra F E] (y : X.pt E),
      y.support ∈ U → Module.finrank F E ≤ r →
      hL y.support ≤ charge F E + M.count D y + ε * hA y.support + c * cost u F

lemma add_le_mul {B : ℝ} (hB : 1 ≤ B) (x y : ℝ) :
    x * B + y ≤ (x + |y|) * B := by
  rw [add_mul]
  exact add_le_add_right ((le_abs_self y).trans (le_mul_of_one_le_right (abs_nonneg _) hB)) _

private lemma margin {B : ℝ} (hB : 1 ≤ B) (x p c ε : ℝ) :
    ε * (x * B) + p + c ≤ (ε * x + |p + c|) * B := by
  rw [← mul_assoc, add_assoc]
  exact add_le_mul hB _ _

theorem bound_of_atlas (S : HeightSpec) (C : CountSpec) (jt : RelativeJacobianBound) [IsProper π]
    [CharZero X.Fn] [Algebra.EssFiniteType ℚ X.Fn]
    (M : ReductionModel π) (hD : IsClosed D) (hg : genericPoint X ∉ D)
    (T : Atlas L D)
    {A : X.Line} (b : Geometry.Big A) {hL hA : X → ℝ}
    (wL : IsWeil L hL) (wA : IsWeil A hA)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) : Bound M D hL hA r ε := by
  unfold Bound
  by_contra! bad

  obtain ⟨m, c, hm⟩ := wL
  -- Generic counterexample with independently selectable additive margins.
  let J := @OpenNhds X.toTopCat (genericPoint X) × PlaceBound × (ℝ → ℝ)
  let U (i : J) : X.Opens := i.1.1 ⊓ ⟨Dᶜ, hD.isOpen_compl⟩
  let P (i : J) := i.2.1
  let R (i : J) := i.2.2
  -- The rate u can depend on the proposed open; violation then
  -- available with the prescribed coefficient at that rate.
  choose u hu gap using fun i =>
    bad (U i) ⟨i.1.2, hg⟩ (fun _ h => h.2)
  choose F fF nF E fE nE alg y mem deg biggap using fun i =>
    gap i (ε * R i (u i) + |(∑ᶠ b, P i b) + c|)
  let t (i : J) := R i (u i) * cost (u i) (F i)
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
  have rr : Tendsto R p atTop := tend.snd.snd
  have tt : NegligibleFieldCost p t F := by
    refine ⟨u, hu, fun d => ?_⟩
    filter_upwards [rr.eventually (eventually_ge_atTop d)] with i hi
    exact mul_le_mul_of_nonneg_right (hi (u i)) (cost_pos _ _).le
  obtain ⟨i, hi⟩ :=
    (asymptotic_bound S C jt M hD hg m T b wA gen ⟨r, deg⟩ pp tt hε).exists
  refine (biggap i).not_ge ((absorb hi (hm _)).trans (add_le_add_right ?_ _))
  exact margin (one_le_cost _ (hu i).le) _ _ _ _

end OAI.NumberTheory.Vojta.Unbounded.Truncated
