module

public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Density
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

namespace OAI.NumberTheory.Vojta.Unbounded.Transfer

public lemma step_ticks {K : Type} [Field K] [NumberField K] (w : Place K) (x : K) :
    Ticks (ArithmeticJacobian.step w) (w.abv x) := by
  cases w with
  | fin v => exact ticks_fin v x
  | inf _ => exact fun h => (lt_irrefl (0 : ℝ) h).elim

variable {ι F K : Type} [Field F] [Field K] {u : Ultrafilter ι} {h : ι → ℝ}
    (B : ι → Type) [∀ i, Field (B i)] [∀ i, NumberField (B i)]
    {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    [∀ i, Algebra (B i) (N i)]
    {φ : F →+* Ultrafield u N}

local notation "Z" => Σ i, Place (N i)

@[expose] public def under (z : (Z)) : Place (B z.1) :=
  z.2.comap (algebraMap (B z.1) _)

@[expose] public def InBase (φ : F →+* Ultrafield u N) (σ : K →+* F) : Prop :=
  ∀ x, ∃ X : ∀ i, B i,
    Ultrafield.mk (fun i => algebraMap (B i) (N i) (X i)) = φ (σ x)

variable (ℓ : ArithmeticLimit u h N φ)

open scoped Classical in
public def stepLimit (σ : K →+* F) (v : ℓ.V) : ℝ :=
  if ∃ x ≠ 0, ℓ.G.abs v (σ x) ≠ 1 then
    limUnder (ℓ.spot v) (fun z => ArithmeticJacobian.step (under B z) / ℓ.scl z)
  else 0

variable {B}

private lemma under_abv (z : (Z)) (x : B z.1) :
    (under B z).abv x = z.2.abv (algebraMap (B z.1) _ x) := Place.abv_comap ..

section Penalty

variable {I : Type} [Fintype I] {σ : K →+* F} {y : I → K} {Y : I → ∀ i, B i}
    (hY : ∀ j, Ultrafield.mk (fun i => algebraMap (B i) (N i) (Y j i)) = φ (σ (y j)))
    (hy : ∀ j, y j ≠ 0)
include hY hy

private lemma penalty_bound :
    ∀ᶠ i in u, ∀ w : Place (N i),
    ArithmeticJacobian.penalty (under B ⟨i, w⟩) (fun j => Y j i) ≤
      ∑ j, |Real.log (w.abv (algebraMap (B i) _ (Y j i)))| := by
  have : ∀ᶠ i in u, ∀ j, algebraMap (B i) (N i) (Y j i) ≠ 0 := eventually_all.mpr fun j =>
    Ultrafield.mk_ne_zero.mp ((hY j) ▸ (map_ne_zero (φ.comp σ)).mpr (hy j))
  filter_upwards [this] with i hi w
  unfold ArithmeticJacobian.penalty
  split
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  next hn =>
    obtain ⟨j, hj⟩ := not_forall.mp hn
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    have ht := step_ticks (under B ⟨i, w⟩) (Y j i)
    rw [under_abv] at ht hj
    exact ht.le_abs_log (w.abv.pos (hi j)) hj

private lemma penalty_ctrl :
    Controlled u ℓ.ρ (fun z => ArithmeticJacobian.penalty (under B z) (fun j => Y j z.1)) := by
  apply (Controlled.sum (fun j => (ℓ.ctrl (hY j)).abs)).mono
  filter_upwards [penalty_bound hY hy] with i hi w
  rw [abs_of_nonneg (ArithmeticJacobian.penalty_nonneg _ _)]
  exact (hi w).trans (le_abs_self _)

private lemma penalty_limit (v : ℓ.V) :
    Tendsto (fun z => ArithmeticJacobian.penalty (under B z) (fun j => Y j z.1) / ℓ.scl z) (ℓ.spot v)
      (𝓝 (if ∀ j, ℓ.G.abs v (σ (y j)) = 1 then 0 else stepLimit B ℓ σ v)) ∧
    (¬ (∀ j, ℓ.G.abs v (σ (y j)) = 1) →
      Tendsto (fun z => ArithmeticJacobian.step (under B z) / ℓ.scl z) (ℓ.spot v) (𝓝 (stepLimit B ℓ σ v))) := by
  split
  next hall =>
    refine ⟨?_, fun hn => (hn hall).elim⟩
    have ht := tendsto_finsetSum Finset.univ fun j _ => (ℓ.val_lim v (hY j)).abs
    simp only [hall, Real.log_one, abs_zero, Finset.sum_const_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => div_nonneg (ArithmeticJacobian.penalty_nonneg ..) (ℓ.scl_pos _).le) ?_
    filter_upwards [(ℓ.proj v).eventually (penalty_bound hY hy)] with z hz
    simp only [abs_div, abs_of_pos (ℓ.scl_pos z), ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hz z.2) (ℓ.scl_pos z).le
  next hn =>
    obtain ⟨j, hj⟩ := not_forall.mp hn
    obtain ⟨g, _, hg, _⟩ := ℓ.integral (penalty_ctrl ℓ hY hy)
    have ht : Tendsto (fun z => ArithmeticJacobian.step (under B z) / ℓ.scl z) (ℓ.spot v) (𝓝 (g v)) := by
      apply (hg v).congr'
      filter_upwards [ℓ.eventual_nonunit v (hY j) hj] with z hz
      rw [ArithmeticJacobian.penalty_of_nonunit]
      intro he
      exact hz ((under_abv ..).symm.trans (he j))
    rw [stepLimit, ite_eq_left ⟨_, hy j, hj⟩, ht.limUnder_eq]
    exact ⟨hg v, fun _ => ht⟩

end Penalty

namespace InBase

variable {σ : K →+* F} (hb : InBase B φ σ)
include hb

private lemma step_lim_or (v : ℓ.V) :
    Tendsto (fun z => ArithmeticJacobian.step (under B z) / ℓ.scl z) (ℓ.spot v) (𝓝 (stepLimit B ℓ σ v)) ∨
    stepLimit B ℓ σ v = 0 := by
  by_cases h : ∃ x ≠ 0, ℓ.G.abs v (σ x) ≠ 1
  · obtain ⟨x, hx, hne⟩ := h
    obtain ⟨X, hX⟩ := hb x
    exact Or.inl ((penalty_limit (Y := fun _ : Unit => X) (y := fun _ => x) ℓ
      (fun _ => hX) (fun _ => hx) v).2 (fun hall => hne (hall ())))
  · exact Or.inr (by rw [stepLimit, ite_eq_right h])

public lemma step_lim {v : ℓ.V} (hv : 0 < stepLimit B ℓ σ v) :
    Tendsto (fun z => ArithmeticJacobian.step (under B z) / ℓ.scl z) (ℓ.spot v) (𝓝 (stepLimit B ℓ σ v)) :=
  (hb.step_lim_or ℓ v).resolve_right hv.ne'

public lemma step_nonneg (v : ℓ.V) : 0 ≤ stepLimit B ℓ σ v := by
  rcases hb.step_lim_or ℓ v with ht|h
  · exact ge_of_tendsto' ht fun z => div_nonneg (ArithmeticJacobian.step_nonneg _) (ℓ.scl_pos z).le
  · exact h.ge

public lemma ticks (v : ℓ.V) (x : K) : Ticks (stepLimit B ℓ σ v) (ℓ.G.abs v (σ x)) := by
  obtain ⟨X, hX⟩ := hb x
  refine fun ht => ℓ.ticks_of_limit v hX (d := fun z => ArithmeticJacobian.step (under B z))
    (hb.step_lim ℓ ht) (.of_forall fun z => ?_) ht
  rw [← under_abv]
  exact step_ticks (under B z) _

private lemma step_meas [Countable K] : AEMeasurable (stepLimit B ℓ σ) ℓ.G.μ := by
  let f (x : {x : K // x ≠ 0}) v :=
    if ∀ _ : Unit, ℓ.G.abs v (σ x) = 1 then 0 else stepLimit B ℓ σ v
  have : stepLimit B ℓ σ = fun v => ⨆ x, f x v := by
    funext v
    have hx : ∃ x, f x v = stepLimit B ℓ σ v := by
      by_cases h : ∃ x ≠ 0, ℓ.G.abs v (σ x) ≠ 1
      · obtain ⟨x, hx, hne⟩ := h
        exact ⟨⟨x, hx⟩, ite_eq_right (fun hall => hne (hall ()))⟩
      · refine ⟨⟨1, one_ne_zero⟩, ?_⟩
        simp only [f, stepLimit, ite_eq_right h, ite_self]
    apply Eq.symm
    apply IsGreatest.csSup_eq
    refine ⟨hx, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only [f]
    split
    · exact hb.step_nonneg ℓ v
    · exact le_rfl
  rw [this]
  refine AEMeasurable.iSup fun x => ?_
  obtain ⟨X, hX⟩ := hb x
  have lim v := (penalty_limit (Y := fun _ : Unit => X) (y := fun _ => x.val) ℓ
    (fun _ => hX) (fun _ => x.prop) v).1
  exact (ℓ.total_limit (penalty_ctrl (y := fun _ => x.val) ℓ (fun _ => hX)
    (fun _ => x.prop)) lim).1.aemeasurable

public lemma steps [Countable K] : (restrict ℓ.G σ).Steps (stepLimit B ℓ σ) := by
  refine ⟨hb.step_meas ℓ, .of_forall (hb.step_nonneg ℓ), .of_forall fun v x => ?_⟩
  change Real.log (ℓ.G.abs v (σ x)) ≤ 0 ∨ stepLimit B ℓ σ v ≤ Real.log (ℓ.G.abs v (σ x))
  rcases le_or_gt (Real.log (ℓ.G.abs v (σ x))) 0 with hn|hp
  · exact Or.inl hn
  · right
    rw [← abs_of_pos hp]
    have h := (Real.log_pos_iff ((ℓ.G.abs v).nonneg _)).mp hp
    exact (hb.ticks ℓ v x).le_abs_log (one_pos.trans h) h.ne'

omit [∀ i, NumberField (N i)] [∀ i, NumberField (B i)] in
private lemma exists_hom :
    ∃ ψ : K →+* Ultrafield u B, ∀ x, Ultrafield.mk
      (fun i => algebraMap (B i) (N i) ((ψ x).rep i)) = φ (σ x) := by
  choose X hX using hb
  let f := Ultrafield.map (u := u) (fun i => algebraMap (B i) (N i))
  let g (x : K) := Ultrafield.mk (u := u) (X x)
  have hg x : f (g x) = φ (σ x) := (Ultrafield.map_mk ..).trans (hX x)
  let ψ : K →+* Ultrafield u B :=
    { toFun := g
      map_zero' := f.injective (by simp [hg])
      map_one' := f.injective (by simp [hg])
      map_add' := fun _ _ => f.injective (by simp [hg])
      map_mul' := fun _ _ => f.injective (by simp [hg]) }
  refine ⟨ψ, fun x => ?_⟩
  rw [← Ultrafield.map_mk, Ultrafield.mk_rep]
  exact hg x

end InBase

private lemma weighted_base {J : Type} [Field J] [NumberField J] [NumberField K]
    (e : J →+* K) (f : Place J → ℝ) :
    (∑ᶠ w : Place K, w.weight * f (w.comap e)) = ∑ᶠ w : Place J, w.weight * f w := by
  by_cases hf : Function.HasFiniteSupport f
  · exact Place.weighted_comap e hf
  rw [finsum_of_infinite_support, finsum_of_infinite_support]
  · exact fun h => hf (h.subset fun w hw => mul_ne_zero w.weight_pos.ne' hw)
  · refine fun h => hf ((h.image (Place.comap e)).subset ?_)
    intro v hv
    obtain ⟨w, rfl⟩ := Place.comap_surjective e v
    exact ⟨w, mul_ne_zero w.weight_pos.ne' hv, rfl⟩

private lemma max_transfer (hl : Tendsto h u atTop)
    {A : Type} [Fintype A] [Nonempty A]
    (c : ∀ i, Place (B i) → A → ℝ) (g : ℓ.V → A → ℝ)
    (glob : ∀ ε, 0 < ε → ∀ᶠ i in u, ∀ sel : Place (B i) → A,
      ∑ᶠ w : Place (B i), w.weight * c i w (sel w) ≤ ε * h i)
    (ctrl : ∀ a, Controlled u ℓ.ρ (fun z => c z.1 (under B z) a))
    (hlim : ∀ v a, Tendsto (fun z => c z.1 (under B z) a / ℓ.scl z)
      (ℓ.spot v) (𝓝 (g v a))) :
    ∫ v, (⨆ a, g v a) ∂ℓ.G.μ ≤ 0 := by
  have ht v : Tendsto (fun z => (⨆ a, c z.1 (under B z) a) / ℓ.scl z)
      (ℓ.spot v) (𝓝 (⨆ a, g v a)) := by
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := g v)
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rw [← ha] at hr
      exact ((hlim v a).eventually (lt_mem_nhds hr)).mono fun z hz =>
        hz.trans_le (div_le_div_of_nonneg_right
          (le_ciSup (Set.finite_range _).bddAbove _) (ℓ.scl_pos _).le)
    · filter_upwards [eventually_all.mpr fun a => (hlim v a).eventually
        (gt_mem_nhds ((le_ciSup (Set.finite_range _).bddAbove a).trans_lt hr))] with z hz
      obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := c z.1 (under B z))
      rw [← hb]
      exact hz b
  refine le_of_forall_gt_imp_ge_of_dense fun ε he => le_of_tendsto
    (ℓ.total_limit (Controlled.iSup ctrl) ht).2 ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0), glob ε he] with i hi hi'
  simp only [under]
  rw [div_le_iff₀ hi, weighted_base (algebraMap (B i) (N i)) (fun w => ⨆ a, c i w a)]
  choose sel hs using fun w => exists_eq_ciSup_of_finite (f := c i w)
  exact (finsum_congr (fun w => congrArg (w.weight * ·) (hs w).symm)).trans_le (hi' sel)

public lemma InBase.logJac [CharZero K] [Countable K] {σ : K →+* F}
    (hb : InBase B φ σ) (r : RationalJacobianBound)
    (hl : Tendsto h u atTop) (hc : NegligibleFieldCost u h B)
    (bd : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i) :
    (restrict ℓ.G σ).LogJac ℚ (stepLimit B ℓ σ) := by
  intro E I _ _ x hx hx' b A _ _ y hy hj
  let j a := b.det (fun k => dlog ℚ (y a k))
  obtain ⟨ψ, hψ⟩ := hb.exists_hom
  have bd' (e : E) : ∃ C : ℝ, ∀ᶠ i in u, height ((ψ e).rep i) ≤ C * h i := by
    obtain ⟨C, hC⟩ := bd (σ e)
    refine ⟨C, ?_⟩
    filter_upwards [hC, Ultrafield.mk_eq_iff.mp (hψ e)] with i hi hi'
    rwa [← height_map (algebraMap (B i) (N i)), hi']
  let c i (w : Place (B i)) a := Real.log (w.abv ((ψ (j a)).rep i)) -
    ArithmeticJacobian.penalty w (fun k => (ψ (y a k)).rep i)
  let g v a := Real.log (ℓ.G.abs v (σ (j a))) -
    if ∀ k, ℓ.G.abs v (σ (y a k)) = 1 then 0 else stepLimit B ℓ σ v
  have hy' a k : (y a k : K) ≠ 0 := (map_ne_zero E.val).mpr (hy a k)
  refine max_transfer ℓ hl c g (fun _ => r hl hc
    (ψ.comp E.val.toRingHom) bd' x hx hx' b y hy j (fun _ => rfl) hj) ?_ ?_
  · intro a
    simp only [c, under_abv]
    exact (ℓ.ctrl (hψ (j a))).sub (penalty_ctrl ℓ (fun k => hψ (y a k)) (hy' a))
  · intro v a
    simp only [c, under_abv, sub_div]
    exact (ℓ.val_lim v (hψ (j a))).sub (penalty_limit ℓ (fun k => hψ (y a k)) (hy' a) v).1

end OAI.NumberTheory.Vojta.Unbounded.Transfer
