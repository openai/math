module

public import OAI.NumberTheory.Langlands.ColorMark
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Height
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Enlarge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Stable
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.SingleTheory
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory

/-! Carriers in detector pool. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms CategoryTheory Filter Topology
open scoped RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal
open Shadow Pairing Axes

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}
  {X : Axes K n} {C : X.Colors} {m : Metering K}

/-- Infrastructure for placing height vectors in detector leg stabilities. -/
structure Rail (C : X.Colors) (m : Metering K) where
  law : X.Law
  valid : C.Valid
  marks : m.Valid
  stable (i) : (C.meter i).HasSt X.d
  I (i) : K.H →ₗᵢ[ℝ] (C.meter i).St X.d
  active (i) {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] K.R} (hr : K.meter.Rational ρ) (x) :
    (C.meter i).v X.d (law.axisAct i ρ hr) x = I i (m.vmap ρ x)

namespace Rail

variable (r : Rail C m)
  {R S : CommAlgCat.{0} k} {ρ : R →ₐ[k] X.d.R} {σ : S →ₐ[k] X.d.R}

abbrev stand : Stand n K.H where
  St i := (C.meter i).St X.d
  I := r.I

abbrev disk (ρ : R →ₐ[k] X.d.R) : Disk k r.stand where
  R := R
  a := X.price ρ
  fee i := fee (C.meter i) ρ
  v i := (C.meter i).v X.d ρ

include r
theorem priced : X.meter.Priced := ⟨r.law.regular, r.law.carries⟩

theorem price (i) : (C.meter i).Priced := ⟨r.valid.regular i, r.valid.carries i⟩

theorem color (hr : X.meter.Rational ρ) (i) : (C.meter i).Rational ρ :=
  fun x => r.valid.rat i (hr x)

theorem total (many : Trop.ManyUnits k R) (hr : X.meter.Rational ρ) :
    X.price ρ = ∑ i, fee (C.meter i) ρ := by
  refine (formula r.priced hr).unique ?_ many
  intro u
  rw [Trop.Price.sum_apply]
  refine (tendsto_finsetSum _ (fun i _ => formula (r.price i) (r.color hr i) u)).congr ?_
  intro n
  rw [← Finset.sum_div]
  exact congrArg (· / _) (r.valid.total (hr _)).symm

theorem vector (hr : X.meter.Rational ρ) (hs : X.meter.Rational σ) (f : R ⟶ S)
    (p : X.P.Move) (e : ∀ y, σ (f y) = X.d.move p (ρ y)) (i x) :
    (r.disk σ).v i (Phi.map f x) = (r.disk ρ).v i x := by
  have := r.stable i
  refine ((r.color hs i).v_comp X.d f x).symm.trans ?_
  rw [show σ.comp f.hom = (X.d.move p).comp ρ from AlgHom.ext e]
  exact (r.color hr i).v_move X.d p x

theorem moves (many : Trop.ManyUnits k R)
    (hr : X.meter.Rational ρ) (hs : X.meter.Rational σ) (f : R ⟶ S)
    (p : X.P.Move) (e : ∀ y, σ (f y) = X.d.move p (ρ y)) :
    (r.disk ρ).Moves (r.disk σ) f where
  fee i := same_fee (r.price i) (r.price i) many (r.color hr i) (r.color hs i) f (by
    intro x
    rw [e]
    exact (((r.valid.play i).pres_move p).height (r.color hr i x)).trans (mul_one _))
  vec := r.vector hr hs f p e

variable [Points.HeightAPI k]

theorem good (many : Trop.ManyUnits k R) (hr : X.meter.Rational ρ) :
    (r.disk ρ).Valid where
  many := many
  price d := (DFunLike.congr_fun (r.total many hr) d).trans (Trop.Price.sum_apply _ _ _)
  bound i x := by
    have := r.stable i
    have := r.valid.regular i
    have := r.valid.carries i
    refine ((r.color hr i).v_le X.d x).trans_eq ?_
    exact congrArg (fun q : RatPSD (Phi R) => q x)
      ((r.color hr i).ok.q_eq_price many)

theorem inactive (i j : Fin n) (h : j ≠ i)
    {μ : R →ₐ[k] K.R} (hu : K.meter.Rational μ) (x) :
    (C.meter j).v X.d (r.law.axisAct i μ hu) x = 0 := by
  have := r.valid.regular j
  have := r.valid.carries j
  have := r.stable j
  have := r.marks.regular
  have : K.meter.Carries K.meter.height := r.marks.total
  have lift : K.meter.Through (C.meter j) 0 (X.axis i) := {
    nonneg := le_rfl
    one := by simpa using r.law.axis_smul i 1
    mul := r.law.axis_mul i
    rat := fun ha => r.valid.rat j (r.law.axis_rat i ha)
    bound := ⟨0, fun a ha => by
      change |(C.score j).height _ - 0 * _| ≤ 0
      rw [r.valid.axis _ _ ha, ite_eq_right h, zero_mul, sub_self, abs_zero]⟩
  }
  have ht : (C.meter j).Rational (r.law.axisAct i μ hu) :=
    fun _ => lift.rat (hu _)
  have k := ht.v_le X.d x
  rw [lift.q hu (fun _ => rfl), zero_mul] at k
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm k (sq_nonneg _)))

/-- Approximating unary points transfer to definite representatives. -/
theorem approach (many : Trop.ManyUnits k S) (hs : X.meter.Rational σ)
    (i) {μ : R →ₐ[k] K.R} (hu : K.meter.Rational μ)
    (f : R ⟶ S) (p : X.P.Move)
    (e : ∀ y, σ (f y) = X.d.move p (X.axis i (μ y)))
    (x : K.H) (q : ℕ → Phi R)
    (t : Tendsto (fun l => m.remainder μ (q l) x) atTop (𝓝 0)) :
    ‖(r.disk σ).j (Legs.single ℝ i x)‖ = ‖x‖ ∧
      Tendsto (fun l => (X.price σ).q.of (Phi.map f (q l))) atTop
        (𝓝 ((r.disk σ).j (Legs.single ℝ i x))) := by
  have := r.marks.regular
  have : K.meter.Carries K.meter.height := r.marks.total
  have := r.law.regular
  have := r.law.carries
  have pres := r.law.play.pres_move p
  have lift : K.meter.Through X.meter 1 (fun a => X.d.move p (X.axis i a)) := {
    nonneg := zero_le_one
    one := by rw [show X.axis i 1 = 1 by simpa using r.law.axis_smul i 1, map_one]
    mul := by intro _ _ ha hb; rw [r.law.axis_mul i ha hb, map_mul]
    rat := fun ha => pres.rat_iff.mpr (r.law.axis_rat i ha)
    bound := ⟨0, fun a ha => by
      change |X.s.height _ - 1 * K.s.height _| ≤ 0
      rw [pres.height (r.law.axis_rat i ha), r.law.axis_height i ha, mul_one, one_mul,
        sub_self, abs_zero]⟩
  }
  have ha : X.meter.Rational (r.law.axisAct i μ hu) := fun _ => r.law.axis_rat i (hu _)
  have eq : X.meter.q σ = (r.disk σ).Q := hs.ok.q_eq_price many
  have v (y) : (r.disk σ).v i (Phi.map f y) = r.stand.I i (m.vmap μ y) :=
    (r.vector ha hs f p e i y).trans (r.active i hu y)
  refine (r.good many hs).approach_single i x (fun l => Phi.map f (q l)) (t.congr (fun l => ?_))
  rw [v, LinearIsometry.inner_map_map, ← eq, lift.q_map hu hs f e, one_mul]
  rfl

end Rail
end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
