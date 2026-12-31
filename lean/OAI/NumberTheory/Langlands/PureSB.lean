module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import OAI.NumberTheory.Langlands.LocalSB
import OAI.NumberTheory.Langlands.RestrictedProduct.Tprod

/-!
# Pure adelic Schwartz–Bruhat tests

Scalar and finite vectors. At almost all places the required local function is
the indicator of the vectors integral there.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K] {ι : Type*}

namespace Adele

/-- Local component of a vector. -/
def vec (v : Place K) (x : ι → Adele K) (i : ι) : v.Comp :=
  x i v

@[simp] theorem vec_apply (v : Place K) (x : ι → Adele K) (i : ι) :
    vec v x i = x i v := rfl

@[fun_prop] theorem continuous_vec (v : Place K) :
    Continuous (vec (ι := ι) v) :=
  continuous_pi fun i => (continuous_eval v).comp (continuous_apply i)

/-- Tensor of scalar functions. -/
def tensorScalar (f : (v : Place K) → v.Comp → ℂ) (x : Adele K) : ℂ :=
  ∏' v, f v (x v)

/-- Tensor of vector functions. -/
def tensor (f : (v : Place K) → (ι → v.Comp) → ℂ) (x : ι → Adele K) : ℂ :=
  ∏' v, f v (vec v x)

end Adele

/-- Family presenting a pure scalar test. -/
structure IsPureScalarSB (f : (v : Place K) → v.Comp → ℂ) : Prop where
  isLocalSB (v : Place K) : IsLocalSB (f v)
  standard : ∀ᶠ v in cofinite, f v = (v.ring : Set _).indicator 1

/-- Family presenting a pure vector test. -/
structure IsPureSB (f : (v : Place K) → (ι → v.Comp) → ℂ) : Prop where
  isLocalSB (v : Place K) : IsLocalSB (f v)
  standard : ∀ᶠ v in cofinite, f v = {x | ∀ i, x i ∈ v.ring}.indicator 1

namespace IsPureScalarSB

variable {f : (v : Place K) → v.Comp → ℂ}

theorem eventually_one (h : IsPureScalarSB f) :
    ∀ᶠ v in cofinite, ∀ x ∈ v.ring, f v x = 1 := by
  filter_upwards [h.standard] with v hv x hx
  rw [hv, Set.indicator_of_mem hx, Pi.one_apply]

theorem multipliable (h : IsPureScalarSB f) (x : Adele K) :
    Multipliable (fun v => f v (x v)) :=
  RestrictedProduct.multipliable h.eventually_one x

theorem continuous (h : IsPureScalarSB f) : Continuous (Adele.tensorScalar f) :=
  RestrictedProduct.continuous_tprod Place.isOpen_ring
    (fun v => (h.isLocalSB v).continuous) h.eventually_one

end IsPureScalarSB

theorem Adele.eventually_vec [Finite ι] (x : ι → Adele K) :
    ∀ᶠ v in cofinite, ∀ i, Adele.vec v x i ∈ v.ring :=
  eventually_all.mpr fun i => (x i).eventually

theorem Adele.eventually_vec_nhds [Finite ι] (x : ι → Adele K) :
    ∀ᶠ p : (ι → Adele K) × Place K in 𝓝 x ×ˢ cofinite, ∀ i, Adele.vec p.2 p.1 i ∈ p.2.ring :=
  eventually_all.mpr fun i =>
    RestrictedProduct.eventually_prod Place.isOpen_ring ((continuous_apply i).tendsto x)

namespace IsPureSB

variable {f : (v : Place K) → (ι → v.Comp) → ℂ}

theorem eventually_one (h : IsPureSB f) :
    ∀ᶠ v in cofinite, ∀ x, (∀ i, x i ∈ v.ring) → f v x = 1 := by
  filter_upwards [h.standard] with v hv x hx
  rw [hv, Set.indicator_of_mem (show x ∈ {x | ∀ i, x i ∈ v.ring} from hx), Pi.one_apply]

variable [Finite ι]

theorem eventually (h : IsPureSB f) (x : ι → Adele K) :
    ∀ᶠ v in cofinite, f v (Adele.vec v x) = 1 := by
  filter_upwards [h.eventually_one, Adele.eventually_vec x] with _ hv hx using hv _ hx

theorem multipliable (h : IsPureSB f) (x : ι → Adele K) :
    Multipliable (fun v => f v (Adele.vec v x)) :=
  multipliable_of_hasFiniteMulSupport (h.eventually x)

theorem continuous (h : IsPureSB f) : Continuous (Adele.tensor f) := by
  refine RestrictedProduct.continuous_tprod_of_locally_finite
    (fun v => (h.isLocalSB v).continuous.comp (Adele.continuous_vec v)) (fun x => ?_)
  filter_upwards [tendsto_snd.eventually h.eventually_one, Adele.eventually_vec_nhds x]
    with _ hv hx using hv _ hx

end IsPureSB

end OAI.NumberTheory.Langlands
