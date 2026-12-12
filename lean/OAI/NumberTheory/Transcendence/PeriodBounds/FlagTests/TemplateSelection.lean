module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ArithmeticData

/-!
# Template selection

*Arithmetic estimates* B10 / *p-adic Schanuel* templates: for clients using the arithmetic price laws,
there are measurable tests, of probability tending to one, to guarantee
the template laws in every resulting cloud.

`Matches` tests rational entries only; the statement thus covers,
e.g., taking p-adic prices over ℂ_p and computing volume and distances
with extensions to bigger fields. `Ceiling` records provenance just
at the level of rational tensors and pointwise upper bound; of course
for choosing actual prices retain membership in the prescribed
supports as well as the template laws.

Cf. Schanuel.GHZ.System for earlier form.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open ExactCosts Tensor Arith EmbeddingLaw MeasureTheory Filter Topology

/-- Agreement of prices on rational tensors. -/
def Matches (f : ValuationType) {v : RPlace} {t u : ℝ} (P : f.Price t) (Q : Warm v u) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℚ),
    f.cost P L (fun i => (x i : ℂ)) = Q.ρ L (fun i => (x i : completedAt v))

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {s : Set RPlace}

def Cool (D : Roof K s) {v : RPlace} {t : ℝ} (Q : Warm v t) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x : X → ℚ),
    Q.ρ L (fun i => (x i : completedAt v)) ≤
      D.bench.ρ L (fun i => (x i : K)) * size v (fun i => (x i : completedAt v)) ^ t

lemma Cool.of_supported {D : Roof K s} {v : RPlace} {hv : v ∈ s} {t : ℝ} {ht : 0 < t}
    {Q : Warm v t} {σ} (h : Q ∈ ((D.sheet t ht).law v hv σ).support) : Cool D Q := by
  intro X _ _ L x
  simpa only [Function.comp_def, map_ratCast] using
    (((D.sheet _ ht).kind _ hv σ).perks Q h).upper L (fun i => (x i : K))

def Ceiling (D : Roof K s) (v : RPlace) {ι : Type} (C : PriceSystem ι) : Prop :=
  ∀ᶠ i in C.U, ∃ Q : Warm v (C.t i), Cool D Q ∧ Matches C.fire (C.price i) Q

structure Lease [OperatorBounds] (D : Roof K s) (v : RPlace) (hv : v ∈ s) where
  good (step t : ℝ) : Set (Warm v t)
  cool {step t : ℝ} {Q : Warm v t} : Q ∈ good step t → Cool D Q
  measurable (step t : ℝ) : MeasurableSet (good step t)
  mass {ι : Type} (l : Filter ι) (step t : ι → ℝ)
    (hs : ∀ i, 0 < step i) (ht : ∀ i, 0 < t i)
    (hz : Tendsto step l (𝓝 0)) (hb : ∃ c, ∀ᶠ i in l, t i ≤ c * step i) :
    Tendsto (fun i => (D.sheet _ (ht i)).joint v hv
      (Prod.snd ⁻¹' good (step i) (t i))) l (𝓝 1)
  flagTemplateLaws {ι : Type} (C : PriceSystem ι) (ha : C.fire.Armed)
    (hg : ∀ᶠ i in C.U, ∃ Q ∈ good (C.step i) (C.t i), Matches C.fire (C.price i) Q) :
    FlagTemplateLaws C

theorem Lease.ceiling [OperatorBounds] {D : Roof K s} {v : RPlace} {hv : v ∈ s}
    (e : Lease D v hv) {ι : Type} (C : PriceSystem ι)
    (hg : ∀ᶠ i in C.U, ∃ Q ∈ e.good (C.step i) (C.t i), Matches C.fire (C.price i) Q) :
    Ceiling D v C := by
  apply hg.mono
  rintro i ⟨Q, h, k⟩
  exact ⟨Q, e.cool h, k⟩

/-- Selection result in template-law form (assembly node). -/
class Optics : Prop extends OperatorBounds where
  select {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {s : Set RPlace}
    (D : Roof K s) (v : RPlace) (hv : v ∈ s) :
    Nonempty (Lease D v hv)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
