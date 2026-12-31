module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Single
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.SingleTheory
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Unique

/-!
# Inverse enlargement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open _root_.CategoryTheory

variable {k L M : Type} [Field k] [Ring L] [Algebra k L] [Ring M] [Algebra k M]
  {B C : CommAlgCat.{0} k}

/-- An acting ring replaced by its image and enlarged by inverses. -/
structure Enlarged (ρ : B →ₐ[k] L) (σ : C →ₐ[k] L) (i : B ⟶ C) : Prop where
  extends' : σ.comp i.hom = ρ
  injective : Function.Injective σ
  inverses (x) : IsUnit (σ x) → IsUnit x
  fraction (z : C) : ∃ x y : B, IsUnit (i y) ∧ z * i y = i x

open FundamentalCurve in
theorem enlarge (ρ : B →ₐ[k] L) :
    ∃ (C : CommAlgCat.{0} k) (σ : C →ₐ[k] L) (i : B ⟶ C), Enlarged ρ σ i := by
  let r := Reading.fixed ρ
  let f := r.localize.eval 0
  let : CommRing f.range := {
    __ := (inferInstance : Ring f.range)
    mul_comm := by
      intro x y
      obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective x
      obtain ⟨y, rfl⟩ := f.rangeRestrict_surjective y
      rw [← map_mul, ← map_mul, mul_comm x y]
  }
  let C : CommAlgCat.{0} k := .of k f.range
  refine ⟨C, f.range.val, CommAlgCat.ofHom (f.rangeRestrict.comp r.inc),
    AlgHom.ext (Reading.localize_inc (r := r) 0), Subtype.val_injective, ?_, ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective x
    intro hx
    exact ((Reading.localize_denom (r := r) (x := x)).mp (fun _ => hx)).map f.rangeRestrict
  · intro x
    obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective x
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj r.denom x
    refine ⟨a, b, ((Reading.inc_isUnit_iff (r := r) _).mpr b.2).map f.rangeRestrict, ?_⟩
    exact (map_mul f.rangeRestrict _ _).symm.trans (congrArg f.rangeRestrict h)

variable {ρ : B →ₐ[k] L} {σ : C →ₐ[k] L} {i : B ⟶ C}

theorem Enlarged.post (h : Enlarged ρ σ i) (f : L →ₐ[k] M)
    (hf : Function.Injective f ∧ ∀ x, IsUnit (f x) → IsUnit x) :
    Enlarged (f.comp ρ) (f.comp σ) i :=
  ⟨by rw [← h.extends']; rfl, hf.1.comp h.injective,
   fun x hx => h.inverses x (hf.2 _ hx), h.fraction⟩

theorem factor_action (f : L →ₐ[k] M) (hf : Function.Injective f) (τ : B →ₐ[k] M)
    (h : ∀ x, ∃ y, f y = τ x) :
    ∃ g : B →ₐ[k] L, f.comp g = τ := by
  let e := AlgEquiv.ofInjective f hf
  refine ⟨e.symm.toAlgHom.comp (τ.codRestrict f.range h), AlgHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨τ x, h x⟩)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
end

/-!
# Elliptic heights and tropical prices for bundle operators

We always use normalized prices, with the fixed field of scalars k. Allow
arbitrary acting algebras (commutative k-algebras acting by rational
arrows). This includes inverse enlargement, for which we exhibit the
dictionary to the manuscript computations, and point to naturality with
respect to coefficient changes, thus also identifying values before
enlargement.

For the intended use on unary inputs k is the original integral scalar
field. See Lamp.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Forms
open scoped Ac
open Filter Topology _root_.CategoryTheory

variable {k : Type} [Field k] {R S : Arith} {s : k →+* R.k} {t : k →+* S.k}
  {A : R.Bundle} {A' : S.Bundle} {B C : CommAlgCat.{0} k}

/-- Action by rational operators. (Normally used with carriers, i.e.,
bundle of positive rank, but not built in.) -/
structure Act (s : k →+* R.k) (A : R.Bundle) (B : CommAlgCat.{0} k) where
  rep : B →ₐ[k] R.End s A.gen
  rat (x : B) : A.Rat A (KEnd.hom (rep x))

namespace Act

variable (a : Act s A B)

def pay : Trop.Price k B :=
  (Reading.fixed a.rep).price (A.meter s)

/-- Normalized height. Use its polarization bil for the pairing. -/
def q [Points k] : RatPSD (Phi B) :=
  (A.meter s).q a.rep

theorem rational : (A.meter s).Rational a.rep :=
  fun x => Bundle.pole_lt_top.mpr (a.rat x)

/-- Paying the stable normalized pole on pencil terms. -/
def Correct (p : Trop.Price k B) : Prop :=
  ∀ x : B, IsUnit x → Tendsto
    (fun n : ℕ => (A.form.pole A.form (KEnd.hom (a.rep x ^ n))).toReal / A.rank / n)
    atTop (𝓝 (p (Trop.pair k x)))

end Act

section priced

variable [Uncountable k] [HavePricing]

local instance regular : (A.meter s).Regular := (HavePricing.priced ..).regular
local instance carries : (A.meter s).Carries (A.meter s).height :=
  (HavePricing.priced ..).carries

namespace Act

variable (a : Act s A B)

theorem correct : a.Correct a.pay := by
  intro x hx
  have hd : x ∈ (Reading.fixed a.rep).denom := fun _ => hx.map a.rep
  rw [pay, a.rational.ok.price_eq]
  simpa only [Reading.cost_fixed, map_pow a.rep] using!
    a.rational.ok.tendsto_pow_beta (fee := (A.meter s).height) hd

theorem unique (h : Trop.ManyUnits k B) (p) (hp : a.Correct p) : p = a.pay :=
  Trop.Price.ext (h.unique _ _ fun u =>
    tendsto_nhds_unique (hp u u.isUnit) (a.correct u u.isUnit))

theorem many (h : ∀ x, IsUnit (a.rep x) → IsUnit x) : Trop.ManyUnits k B :=
  a.rational.ok.manyUnits_of_saturated a.rational.ok (fun x hx _ => h x (hx 0))

theorem pay_comp (b : Act s A C) (f : C ⟶ B) (h : a.rep.comp f.hom = b.rep) (D) :
    b.pay D = a.pay (Trop.map f.hom D) := by
  rw [pay, ← h]
  exact a.rational.ok.price_comp _ _

theorem after_enlargement (σ : C →ₐ[k] R.End s A.gen) (i : B ⟶ C)
    (h : Enlarged a.rep σ i) :
    ∀ z : C, A.Rat A (KEnd.hom (σ z)) := by
  intro z
  obtain ⟨x, y, hy, hz⟩ := h.fraction z
  have e u : σ (i u) = a.rep u := AlgHom.congr_fun h.extends' u
  obtain ⟨v, hv⟩ := e y ▸ hy.map σ
  have he : σ z * (v : R.End s A.gen) = a.rep x := by
    rw [hv, ← e, ← map_mul, hz, e]
  rw [← Units.eq_mul_inv_iff_mul_eq] at he
  have hv' := Meter.Regular.rat_inv v (hv.symm ▸ a.rational y)
  rw [he]
  exact Bundle.pole_lt_top.mp (Meter.Regular.rat_mul (a.rational x) hv')

variable [Points k] [Points.HeightAPI k]

theorem theta (h : Trop.ManyUnits k B) (p) :
    (∃ D, Phi.Lift p D) ∧ (∀ D, Phi.Lift p D → a.q p = a.pay D) :=
  ⟨Phi.exists_lift h.isFlatRing p, fun _ hD => a.rational.ok.q_price hD⟩

theorem bil_comp (b : Act s A C) (f : C ⟶ B) (h : a.rep.comp f.hom = b.rep) (p p') :
    b.q.bil p p' = a.q.bil (Phi.map f p) (Phi.map f p') := by
  rw [q, ← h]
  exact a.rational.bil_comp _ _ _

end Act

end priced

/-- Transport with coarse height scaling. -/
structure Exchange (A : R.Bundle) (A' : S.Bundle) (c : ℝ)
    (f : R.End s A.gen →ₐ[k] S.End t A'.gen) : Prop where
  nonneg : 0 ≤ c
  pos : 0 < A.rank → 0 < A'.rank
  reflects : Function.Injective f ∧ ∀ x, IsUnit (f x) → IsUnit x
  rat (x) : A.Rat A (KEnd.hom x) → A'.Rat A' (KEnd.hom (f x))
  bound : ∃ d, ∀ x, A.Rat A (KEnd.hom x) →
    |(A'.meter t).height (f x) - c * (A.meter s).height x| ≤ d

namespace Exchange

variable {c : ℝ} {f : R.End s A.gen →ₐ[k] S.End t A'.gen}
  (e : Exchange A A' c f) (a : Act s A B)

/-- Transport action. -/
def take (e : Exchange A A' c f) (a : Act s A B) : Act t A' B where
  rep := f.comp a.rep
  rat _ := e.rat _ (a.rat _)

include e

private theorem through : (A.meter s).Through (A'.meter t) c f where
  nonneg := e.nonneg
  one := map_one _
  mul _ _ := map_mul ..
  rat hx := Bundle.pole_lt_top.mpr (e.rat _ (Bundle.pole_lt_top.mp hx))
  bound := e.bound.imp (fun _ h _ hx => h _ (Bundle.pole_lt_top.mp hx))

variable [Uncountable k] [HavePricing]

attribute [local instance] regular carries

theorem pay (D) : (e.take a).pay D = c * a.pay D := by
  rw [Act.pay, Act.pay, (e.take a).rational.ok.price_eq, a.rational.ok.price_eq]
  obtain ⟨d, hd⟩ := e.through.bound
  refine Reading.Scales.beta (e.take a).rational.ok a.rational.ok
    (Reading.scales_fixed (e.take a).rational a.rational e.nonneg d ?_) D
  intro x y _ hy
  rw [show (e.take a).rep = f.comp a.rep from rfl, AlgHom.comp_apply, AlgHom.comp_apply,
    ← e.through.inverse (a.rational y) hy, ← map_mul]
  apply hd _ (Meter.Regular.rat_mul (a.rational x) _)
  obtain ⟨v, hv⟩ := hy
  rw [← hv, Ring.inverse_unit]
  exact Meter.Regular.rat_inv v (hv.symm ▸ a.rational y)

theorem bil [Points k] [Points.HeightAPI k] (p p') :
    (e.take a).q.bil p p' = c * a.q.bil p p' :=
  e.through.bil (τ := (e.take a).rep) a.rational (fun _ => rfl) p p'

end Exchange

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
