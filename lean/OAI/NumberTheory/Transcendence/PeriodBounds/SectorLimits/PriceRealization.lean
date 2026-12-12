module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.CyclicSectors
public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.LocalPrices
import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.SectorFormula
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth

/-!
## Bid realization and local formula

Pull the sector formula back through the coefficient lift.
A common coefficient field is enough.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

open ExactCosts Arith Filter Topology OAI.NumberTheory.Transcendence.PadicSchanuel OAI.NumberTheory.Transcendence.Schanuel.Presentation MeasureTheory
attribute [local instance] Arith.primes_fact

variable {X : Type} {v : RPlace} {t : ℝ} (ext : LocalWeights.NonarchimedeanPriceExtension)

structure LocalPriceRealization (P : Warm v t) where
  fire : ValuationType
  price : fire.Price t
  ι : completedAt v →+* ℂ
  vals (z) : fire.v (ι z) = ‖z‖
  costs {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    fire.cost price L (ι ∘ x) = P.ρ L x

include ext in
private lemma glimmer (P : Warm v t) : Nonempty (LocalPriceRealization P) := by
  cases v with
  | none =>
    exact ⟨.mk .arch P (.id _) (fun _ => rfl) (fun _ _ => rfl)⟩
  | some p =>
    obtain ⟨_, ⟨Q⟩⟩ := ext p
    exact ⟨.mk (.frost .full) (Q.up P) Q.ι Q.norm (fun L x => Q.eq P L x)⟩

def LocalPriceRealization.wheel {P : Warm v t} (R : LocalPriceRealization P) : Wheel :=
  ⟨R.fire,t,R.price,.east⟩

variable [Fintype X] [Nonempty X] (P : Warm v t) {A : Layout Plane X}
  {s : X → ℝ} {x : X → completedAt v}

def SectorPriceBound (P : Warm v t) (A : Layout Plane X) (x : X → completedAt v)
    (s : X → ℝ) (b : ℝ) : Prop :=
  ∀ n, 0 < n → ∀ q : Sector A n, piece q x ≠ 0 →
    P.log (A.pow n) (piece q x) + total s n (sample q) ≤ n * b

lemma cast_ne {K F : Type} [Field K] [Field F] {Y : Type} (ι : K →+* F) {y : Y → K} :
    ι ∘ y ≠ 0 ↔ y ≠ 0 := by
  simp [funext_iff]

private lemma wheel_test {K : Type} [Field K]
    (o : Wheel) (a : K →+* completedAt v) (r : K →+* ℂ)
    (m : ∀ {Y : Type} [Fintype Y] [Nonempty Y] (L : Layout Plane Y) (y),
      o.cost L (r ∘ y) = P.ρ L (a ∘ y))
    {y : X → K} (hy : y ≠ 0) (hs : IsScore A s) {d} (h : Laced o.fire o.t A s d)
    (b : ℝ) :
    Real.log (o.cost A ((r ∘ y) * d)) ≤ b ↔ SectorPriceBound P A (a ∘ y) s b := by
  rw [lacquer _ hs h ((cast_ne _).mpr hy)]
  refine forall_congr' (fun n => forall_congr' (fun _ => forall_congr' fun q => ?_))
  rw [← piece_map,← piece_map,cast_ne,cast_ne,m]
  rfl

lemma award {K : Type} [Field K]
    (o : Wheel) (a : K →+* completedAt v) (r : K →+* ℂ)
    (m : ∀ {Y : Type} [Fintype Y] [Nonempty Y] (L : Layout Plane Y) (y),
      o.cost L (r ∘ y) = P.ρ L (a ∘ y))
    {y : X → K} (hy : y ≠ 0) (hs : IsScore A s) {d} (h : Laced o.fire o.t A s d) :
    Real.log (o.cost A ((r ∘ y) * d)) = bid P A (a ∘ y) s := by
  have e := wheel_test P o a r m hy hs h
  exact (IsLeast.csInf_eq (s := {b | SectorPriceBound P A (a ∘ y) s b})
    ⟨(e _).mp le_rfl,fun _ hb => (e _).mpr hb⟩).symm

private lemma LocalPriceRealization.award' {P : Warm v t} (R : LocalPriceRealization P) (hx : x ≠ 0)
    (hs : IsScore A s) {d} (h : Laced R.fire t A s d) :
    Real.log (R.wheel.cost A ((R.ι ∘ x) * d)) = bid P A x s :=
  award P R.wheel (.id _) R.ι R.costs hx hs h

include ext

lemma bid_test (hx : x ≠ 0) (hs : IsScore A s) (b) :
    bid P A x s ≤ b ↔ SectorPriceBound P A x s b := by
  obtain ⟨R⟩ := glimmer ext P
  obtain ⟨d,h⟩ := lace R.fire t hs
  rw [← R.award' hx hs h]
  exact wheel_test P R.wheel (.id _) R.ι R.costs hx hs h b

lemma measurable_bid (hx : x ≠ 0) (hs : IsScore A s) :
    Measurable fun P : Warm v t => bid P A x s := by
  apply measurable_of_Iic
  intro b
  change MeasurableSet {P | bid P A x s ≤ b}
  simp_rw [bid_test ext _ hx hs, SectorPriceBound, Set.ofPred_forall]
  exact .iInter fun n => .iInter fun _ => .iInter fun q => .iInter fun _ =>
    measurableSet_le ((Warm.continuous_log _ _).measurable.add_const _) measurable_const

lemma bid_gap (hx : x ≠ 0) (hs : IsScore A s) {s'} (hs' : IsScore A s')
    (b : ℝ) (hb : ∀ i, s i - s' i ≤ b) :
    bid P A x s - bid P A x s' ≤ b := by
  rw [sub_le_iff_le_add,bid_test ext _ hx hs]
  intro n hn q hq
  have h := (bid_test ext P hx hs' _).mp le_rfl n hn q hq
  have k : total s n (sample q) - total s' n (sample q) ≤ n * b := by
    simpa [total] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb (sample q i))
  linarith

private lemma effects {S : Type} [Fintype S] (L : Layout S X) (pos : S → Plane)
    (hx : x ≠ 0) : Effects P L pos x := by
  obtain ⟨R⟩ := glimmer ext P
  have hs (u) := (facets.additive L u).map pos
  have tc : ∀ {Y : Type} [Fintype Y] [Nonempty Y] (M : Layout Plane Y) z,
      P.log M z = Real.log (R.wheel.cost M (R.ι ∘ z)) :=
    fun M z => congrArg _ (R.costs M z).symm
  have cost (d : LocalUnitFactors L v) :
      P.log (L.map pos) (luminous d x) = bid P (L.map pos) x (stain (tones t d)) := by
    rw [tc]
    let m (i : S) (j) := R.ι (d i (L.coord i j))
    let y (j) := ∏ i, m i j
    have e : R.ι ∘ luminous d x = (R.ι ∘ x) * y := by ext; simp [luminous,y,m]
    rw [e]
    refine R.award' hx (hs _) ⟨Layout.Pure.map ?_ _, fun j => ?_⟩
    · exact Layout.pure_prod (fun i _ =>
        ((L.at_coord i).then_apply (fun z => R.ι (d i z))).pure)
    · simp only [y, m, map_prod, R.vals, stain, Finset.sum_apply, swatch, tones,
        Finset.sum_div, Real.exp_sum]
      have ne : t ≠ 0 := R.wheel.t_pos.ne'
      exact Finset.prod_congr rfl fun _ _ => by
        rw [mul_div_cancel_left₀ _ ne, Real.exp_log (norm_pos_iff.mpr (Units.ne_zero _))]
  refine ⟨?_,cost,?_,?_,?_⟩
  · intro d e
    exact hx (funext fun j =>
      (mul_eq_zero.mp (congrFun e j)).resolve_right (Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _))
  · intro u u'
    exact bid_gap ext P hx (hs u) (hs u') _ (le_ciSup (Set.finite_range _).bddAbove)
  · intro u ι l d hd
    have k : Tendsto (fun a => stain (tones t (d a))) l (𝓝 (stain u)) := by
      refine tendsto_pi_nhds.mpr fun j => ?_
      simp only [stain,Finset.sum_apply]
      exact tendsto_finsetSum _ (fun i _ => hd i _)
    simp_rw [cost]
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun a => ?_)
      (tendsto_iff_dist_tendsto_zero.mp k)
    rw [Real.dist_eq,abs_sub_le_iff]
    have ab (j) := abs_sub_le_iff.mp
      (dist_le_pi_dist (stain (tones t (d a))) (stain u) j)
    exact ⟨bid_gap ext P hx (hs _) (hs _) _ (fun j => (ab j).1),
      bid_gap ext P hx (hs _) (hs _) _ (fun j => (ab j).2)⟩
  · intro u fine b
    obtain ⟨d,h⟩ := lace R.fire t (hs u)
    rw [← R.award' hx (hs u) h,
      overlay _ u fine pos h ((cast_ne _).mpr hx)]
    refine forall_congr' (fun n => forall_congr' (fun _ => forall_congr' fun w => ?_))
    have e : panel u fine (R.ι ∘ x) w = R.ι ∘ chip u fine x w := by
      ext
      simp only [panel,foil,chip,Pi.mul_apply,Function.comp_apply]
      split <;> simp [tpow,tpi]
    rw [tc,e,cast_ne]

theorem LocalPriceLaws.of_prerequisites : LocalPriceLaws where
  effects P L pos _ hx := SectorLimits.effects ext P L pos hx
  approximate _ v t ht u := by
    have h (r : ℝ) (n : ℕ) :
        ∃ z : (completedAt v)ˣ, let b := Real.exp (r / t)
          b ≤ ‖(z : completedAt v)‖ ∧ ‖(z : completedAt v)‖ ≤ b + 1/(n+1 : ℝ) := by
      obtain ⟨z,lo,hi⟩ := Curves.DiskEstimates.lt_norm_lt (completedAt v) (Real.exp_pos (r/t)).le
        (lt_add_of_pos_right _ (show 0 < 1/(n+1 : ℝ) by positivity))
      exact ⟨Units.mk0 z (norm_pos_iff.mp ((Real.exp_pos _).trans lo)),lo.le,hi.le⟩
    choose z hz using h
    refine ⟨fun n i j => z (u i j) n, fun i j => ?_⟩
    have hn : Tendsto (fun n => ‖(z (u i j) n : completedAt v)‖) atTop (𝓝 (Real.exp (u i j / t))) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (Real.exp (u i j / t))))
        (fun n => (hz _ n).1) (fun n => (hz _ n).2)
    simpa [tones,mul_div_cancel₀ _ ht.ne'] using (hn.log (Real.exp_pos _).ne').const_mul t

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
