module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Single
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Unique

/-! Algebra actions for carriers: inverse enlargement, characterization of price. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve CategoryTheory Filter Topology

variable {k L L' : Type} [Field k] [Ring L] [Algebra k L] [Ring L'] [Algebra k L']
  {m : Meter k L} {m' : Meter k L'}
  {R S : CommAlgCat.{0} k}

/-- The displayed commutative algebra is already the image, enlarged by inverses. -/
structure Full (ρ : R →ₐ[k] L) : Prop where
  inj : Function.Injective ρ
  unit (x) : IsUnit (ρ x) → IsUnit x

/-- Characterize particular enlargement. -/
structure Envelope (ρ : R →ₐ[k] L) (σ : S →ₐ[k] L) (f : R ⟶ S) : Prop extends Full σ where
  agrees (x) : σ (f x) = ρ x
  fraction (y : S) : ∃ a b, IsUnit (ρ b) ∧ y * f b = f a

variable {ρ : R →ₐ[k] L}

theorem Full.many (h : Full ρ) [m.Regular] (hr : m.Rational ρ) : Trop.ManyUnits k R :=
  hr.ok.manyUnits_of_saturated hr.ok fun x hx _ => h.unit x (hx 0)

theorem enlarge [m.Regular] (hr : m.Rational ρ) :
    ∃ (S : CommAlgCat.{0} k) (σ : S →ₐ[k] L) (f : R ⟶ S),
      Envelope ρ σ f ∧ m.Rational σ := by
  let r := Reading.fixed ρ
  let g := r.localize.eval 0
  let : CommRing g.range :=
    { (inferInstance : Ring g.range) with
      mul_comm := fun x y => by
        obtain ⟨a,rfl⟩ := g.rangeRestrict_surjective x
        obtain ⟨b,rfl⟩ := g.rangeRestrict_surjective y
        rw [← map_mul, ← map_mul, mul_comm] }
  let A := CommAlgCat.of k g.range
  let g' : r.Local →ₐ[k] A := g.rangeRestrict
  have onto : Function.Surjective g' := g.rangeRestrict_surjective
  let f : R ⟶ A := CommAlgCat.ofHom (g'.comp r.inc)
  refine ⟨A,g.range.val,f, ⟨⟨Subtype.val_injective,?_⟩,fun x => Reading.localize_inc 0 x,?_⟩,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := onto y
    intro hz
    have : z ∈ r.localize.denom := fun _ => hz
    exact (Reading.localize_denom.mp this).map g'
  · intro y
    obtain ⟨z,rfl⟩ := onto y
    obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj r.denom z
    refine ⟨a,b,b.property 0,?_⟩
    change g' z * g' _ = g' _
    rw [← map_mul]
    exact congrArg g' e
  · intro y
    obtain ⟨z,rfl⟩ := onto y
    exact hr.ok.localize.rat 0 z

abbrev fee (m : Meter k L) (ρ : R →ₐ[k] L) : Trop.Price k R :=
  (Reading.fixed ρ).price m

/-- Stable pole formula. -/
def Formula (m : Meter k L) (ρ : R →ₐ[k] L) (a : Trop.Price k R) : Prop :=
  ∀ u : Rˣ, Tendsto (fun n : ℕ => m.height (ρ ((u : R)^n)) / n)
    atTop (𝓝 (a (Trop.pair k (u : R))))

theorem formula (h : m.Priced) (hr : m.Rational ρ) : Formula m ρ (fee m ρ) := by
  intro u
  have := h.regular
  have := h.carries
  rw [fee, hr.ok.price_eq]
  simpa only [Reading.cost_fixed] using
    hr.ok.tendsto_pow_beta m.height (x := (u : R)) (fun _ => u.isUnit.map ρ)

theorem Formula.unique {a b} (fa : Formula m ρ a) (fb : Formula m ρ b)
    (many : Trop.ManyUnits k R) : a = b :=
  Trop.Price.ext (many.unique a b fun u => tendsto_nhds_unique (fa u) (fb u))

variable {σ : S →ₐ[k] L'}

theorem scale_fee (h : m.Priced) (h' : m'.Priced) (many : Trop.ManyUnits k R)
    (hr : m.Rational ρ) (hs : m'.Rational σ) {c : ℝ} (c0 : 0 ≤ c)
    (f : R ⟶ S) (e : ∀ x, m'.height (σ (f x)) = c * m.height (ρ x)) (D) :
    fee m' σ (Trop.map f.hom D) = c * fee m ρ D := by
  have := h.regular
  have := h.carries
  have := h'.regular
  have := h'.carries
  rw [fee, fee, hr.ok.price_eq, ← hs.ok.price_comp]
  rw [(hs.ok.comp f.hom).price_eq]
  refine (hs.comp f).ok.beta_of_coarse hr.ok c0 many 0 ?_ D
  intro x
  rw [Reading.cost_fixed, Reading.cost_fixed]
  exact le_of_eq (by rw [← e]; simp)

theorem same_fee (h : m.Priced) (h' : m'.Priced) (many : Trop.ManyUnits k R)
    (hr : m.Rational ρ) (hs : m'.Rational σ)
    (f : R ⟶ S) (e : ∀ x, m'.height (σ (f x)) = m.height (ρ x)) (D) :
    fee m' σ (Trop.map f.hom D) = fee m ρ D := by
  simpa only [one_mul] using scale_fee h h' many hr hs zero_le_one f (by simp [e]) D

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
