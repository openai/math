module

public import OAI.NumberTheory.Langlands.Tensor.Joint.Places
public import OAI.NumberTheory.Langlands.Tensor.Products
public import OAI.NumberTheory.Langlands.MeanBasic
import OAI.NumberTheory.Langlands.Mean.Measure

/-! Transfer a law at one finite place to a mean on pair space. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Joint

open Finset _root_.NumberField MeasureTheory
open scoped Classical BigOperators


variable {X K A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Field K] [NumberField K] [Field A]
  {p : Nat.Primes} {H : Price X A}

theorem dist_scale (s : ℝ) (hs : 0 < s) (x y : X) :
    dist (s • x) (s • y) = s * dist x y := by
  simp [dist_smul₀, abs_of_pos hs]

theorem scaled {τ} (h : H.MetricLaw τ) {r} (hr : 0 < r) :
    (H.rescale r).MetricLaw (τ.times r hr) := by
  apply h.similarity hr
  intro x y
  rw [dist_scale _ (inv_pos.mpr hr), mul_inv_cancel_left₀ hr.ne']

theorem loss_nonneg (hh : H.MetricLaw .trivial)
    {r} (hr : 0 < r) {α} [Finite α] (F : Format X α) {t} (ht : t ≠ 0) (s : Pair X A p) :
    0 ≤ loss H r F t s ↔ (s.price.rescale r).eval F t ≤ H.eval F t := by
  obtain ⟨_,_,_,_,h⟩ := basic s
  rw [loss, sub_nonneg, ← WithBot.coe_le_coe,
    coe_unbotD (((scaled h hr).bot_iff ..).not.mpr ht),
    coe_unbotD ((hh.bot_iff ..).not.mpr ht)]

omit [NumberField K] in
theorem post_ne (j : K →+* A) {α} {t : α → K} (ht : t ≠ 0) : j ∘ t ≠ 0 :=
  fun e => ht (funext (fun x => j.injective (by rw [Pi.zero_apply,map_zero]; exact congrFun e x)))

theorem int_bound (j : K →+* A) (v : FinPlace K) {x} (h : IsIntegral ℤ (j x)) :
    v.toPlace.abv x ≤ 1 :=
  v.abv_int_le_one ⟨x, (isIntegral_algHom_iff j.toIntAlgHom j.toIntAlgHom.injective).mp h⟩

/-- Target expectation of loss. -/
@[expose]
def due (P : Price X K) {L : Type} [Field L] (f : K →+* L)
    (μ : ProbabilityMeasure (Price X L)) (r : ℝ)
    {α} [Finite α] (F : Format X α) (t : α → K) : ℝ :=
  (P.eval F t).unbotD 0 -
    ∫ q, ((q.rescale r).eval F (f ∘ t)).unbotD 0 ∂μ.toMeasure

theorem transfer [WidthAPI] (hh : H.MetricLaw .trivial) (hom : H.Homogeneous)
    (j : K →+* A) (v : FinPlace K)
    (f : A →+* Cp v.p) (hf : ∀ x, ‖f (j x)‖ = v.toPlace.abv x)
    {μ} (law : Price.LawCompares μ (H.over j) (f.comp j) (unit v.p))
    (hp : v.p = p) :
    ∃ m : Mean (Pair X A p),
      (∀ {L : Type} [Field L] [NumberField L] (i : L →+* K) (w : FinPlace L),
        m ((event (j.comp i) w).indicator (fun _ => 1)) =
          if v.restrict i = w then 1 else 0) ∧
      ∀ {α} [Finite α] (F : Format X α) (t), t ≠ 0 →
        (∀ a, IsIntegral ℤ (j (t a))) →
        ∀ r, 0 < r →
        m (fun s => min 0 (loss H r F (j ∘ t) s)) = 0 ∧
        m (loss H r F (j ∘ t)) = due (H.over j) (f.comp j) μ r F t := by
  subst p
  have localLaw := Price.LawCompares.local_draw (V := Venue.cp v (f.comp j) hf) law
    (hh.over (Tariff.compatible_trivial _)) (hom.over j) dist_scale
  obtain ⟨m,hm⟩ := Mean.exists_integral_subtype μ.toMeasure localLaw.mass
  let pair (x : μ.toMeasure.support) : Pair X A v.p :=
    ⟨_, _, f, x, (law.support x x.2).toMetricLaw, rfl,rfl⟩
  refine ⟨m.map pair, ?_, ?_⟩
  · intro L _ _ i w
    erw [Mean.map_apply]
    apply Eq.trans _ (m.const _)
    apply m.congr
    intro x
    have h : pair x ∈ event (j.comp i) (v.restrict i) :=
      fun z => (hf _).trans (v.abv_restrict i z).symm
    split
    · next e => subst w; exact Set.indicator_of_mem h _
    · next e => exact Set.indicator_of_notMem (fun h' => e (unique h h')) _
  · intro α _ F t ht hi r hr
    have same x :
        ((pair x).price.rescale r).eval F (j ∘ t) =
          (x.val.rescale r).eval F (⇑(f.comp j) ∘ t) := by
      rw [Price.rescale_eval, Price.rescale_eval]
      rw [show (pair x).price = x.val.over f from rfl, Price.over_eval]
      rfl
    constructor
    · erw [Mean.map_apply]
      apply Eq.trans _ (m.const _)
      apply m.congr
      intro x
      apply min_eq_left
      apply (loss_nonneg hh hr _ (post_ne j ht) _).mpr
      erw [same, ← Price.over_eval H]
      refine (localLaw.bound x.val x.2 r hr F t ht).trans ?_
      apply add_le_of_nonpos_right
      exact WithBot.coe_le_coe.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le
        (v.logF_nonpos_iff.mpr (fun a => int_bound j v (hi a))))
    · erw [Mean.map_apply,due,Price.over_eval, ← hm _ (law.integrable_rescale hr F _)]
      apply Eq.trans _ (congrArg (· - _) (m.const _))
      rw [← map_sub]
      exact m.congr (fun x => by erw [loss, same]; rfl)

end OAI.NumberTheory.Langlands.Tensor.Joint
