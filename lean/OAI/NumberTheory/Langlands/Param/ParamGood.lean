module

public import OAI.NumberTheory.Langlands.ParamDefs
public import OAI.NumberTheory.Langlands.Prime
import OAI.NumberTheory.Langlands.FRep.NoSmall
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.Slice

/-!
# Good primes for a parameter
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Param
open _root_.Filter Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (E : Param (ZF K ι))

/-- A place is good for E if E doesn't see the time-zero stabilizers. -/
def GoodAt (v : FinPlace F) : Prop :=
  goodAt K ι v {k | E.rep.ρ (1,k) = 1}

theorem eventually_goodAt [PrimeDistribution K] :
    ∀ᶠ v in cofinite, E.GoodAt v := by
  obtain ⟨U,hU,nss⟩ := E.isContinuous_rep.exists_small
  let i : KF K ι →ₜ* ZF K ι := .inr _ _
  rw [← map_one i] at hU
  filter_upwards [PrimeDistribution.small ι ((map_continuous i).continuousAt hU)]
    with v hv x hx k hk
  refine nss (((x.DF ι).toSubgroup.comap i.toMonoidHom).map i.toMonoidHom)
    ?_ (show i k ∈ _ from ⟨k,hk,rfl⟩)
  rintro _ ⟨y,hy,rfl⟩
  exact hv x hx y hy

variable {E} {v : FinPlace F} {z y : ZF K ι}

theorem GoodAt.roots_eq_of_slice (h : E.GoodAt v) {t}
    (hz : z ∈ placeSlice K ι v t) (hy : y ∈ placeSlice K ι v t) :
    E.roots z = E.roots y := by
  obtain ⟨k, e, he, heq⟩ := goodAt.conjugate h hz hy
  rw [← roots_conj E (1,k), heq]
  unfold roots FRep.roots FRep.charpoly
  change E.rep.ρ (1,e) = 1 at he
  rw [map_mul, he, one_mul]

theorem GoodAt.roots_eq (h : E.GoodAt v)
    (hz : z ∈ frobs K ι v) (hy : y ∈ frobs K ι v) :
    E.roots z = E.roots y := h.roots_eq_of_slice hz hy

theorem GoodAt.roots_inv_eq (h : E.GoodAt v)
    (hz : z ∈ frobs K ι v) (hy : y ∈ frobs K ι v) :
    E.roots z⁻¹ = E.roots y⁻¹ := by rw [roots_inv, roots_inv, h.roots_eq hz hy]
