module

public import OAI.NumberTheory.Langlands.Jensen.PowerControl
import OAI.NumberTheory.Langlands.Jensen.ExpBound.ExpEstimates
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Change of origin for primitive joint criterion

For use at a fixed evaluation. For clarity about scope in Paper 1
standalone results: the criterion tolerates the tail condition based at an
arbitrary fixed point, not just the formal origin. In particular this
supports using `calculus:primitives` that way for `:join`/`:charged`.
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen

open Geometry.Langlands

open Rack BLine Filter Topology MeasureTheory

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {U : Set (BLine K)} {x : K → S A}

lemma RebasedOn.of_const {o : S A}
    (hl : ∀ z, pt z ∈ U → ∀ᶠ y in 𝓝 z, x y = x z)
    (ht : ∀ p ∈ U, ∃ c > 0, ∃ M, ∀ᶠ z in p.cn, ExpBound (displacement o (x z)) c M) :
    RebasedOn U x where
  tail := ⟨o,ht⟩
  small z hz c _ M hM := by
    filter_upwards [hl z hz] with y hy
    simp [hy, displacement_self, ExpBound, hM.le]
    exact integrable_dirac (by simp)

lemma RebasedOn.reg (hx : RebasedOn U x) : RegOn U x where
  cont z hz := Metric.tendsto_nhds.mpr fun ε hε => by
    filter_upwards [hx.small z hz 2 (by norm_num) (1 + ε^2/2) (by nlinarith)] with y hy
    rw [dist_comm]
    nlinarith [hy.dist_sq_le (by norm_num)]
  bounded p hp := by
    obtain ⟨o,ht⟩ := hx.tail
    obtain ⟨c,hc,M,h⟩ := ht p hp
    refine ⟨√((M - 1) / (c^2 / 4)) + dist o 0, ?_⟩
    filter_upwards [h] with z hz
    apply (dist_triangle _ o _).trans
    gcongr
    rw [dist_comm]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀' (by positivity)).mpr (hz.dist_sq_le hc.le))

/-- Variant of `PrimitiveWorks.on`, allowing rebased tail estimates. -/
theorem on_rebased [IsAlgClosed K] [CompleteSpace K] {g : Gens S K} {i : Side}
    (hc : S.Convolution) (hU : IsOpen U)
    (ht : ∀ {A} {x}, x ∈ g A → RebasedOn U x)
    (hr : ∀ {A} {x}, x ∈ g A → HarmOn U (fun z => rk (x z)))
    (h : SampleTestOn S U g i) :
    On S U g :=
  (Power.estimates_rebased hc ht i).on hc hU (fun hx => (ht hx).reg) hr h

end OAI.NumberTheory.Langlands.Jensen
