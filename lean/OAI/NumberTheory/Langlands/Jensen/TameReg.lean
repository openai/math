module

public import OAI.NumberTheory.Langlands.Jensen.Curve
public import OAI.NumberTheory.Langlands.Jensen.TameDefs
import OAI.NumberTheory.Langlands.Jensen.ExpBound.ExpEstimates

/-!
# Tameness implies metric regularity
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen

open BLine Filter Topology

variable {C : Ac} [Tensor C] [Rows C] {A : Row C}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {U : Set (BLine K)}
variable {E : Type*} {T : E → LMS C} {x : (e : E) → K → T e A}

lemma UniformTameOn.cont_dist (hx : UniformTameOn U x)
    {z} (hz : pt z ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∀ e, dist (x e y) (x e z) ≤ ε := by
  filter_upwards [hx.small _ hz 2 (by norm_num) (1 + ε^2) (by nlinarith)] with y hy
  intro e
  rw [dist_comm]
  nlinarith [(hy e).dist_sq_le (by norm_num)]

lemma UniformTameOn.bound_dist (hx : UniformTameOn U x)
    {p} (hp : p ∈ U) :
    ∃ B, ∀ᶠ z in p.cn, ∀ e, dist (x e z) 0 ≤ B := by
  obtain ⟨c,hc,M,h⟩ := hx.tail p hp
  refine ⟨√((M - 1) / (c^2 / 4)), ?_⟩
  filter_upwards [h] with z hz
  intro e
  rw [dist_comm]
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' (by positivity)).mpr
    ((hz e).dist_sq_le hc.le))

lemma TameOn.reg {S : LMS C} {y : K → S A}
    (hy : TameOn U y) : RegOn U y := by
  have h : UniformTameOn (S := fun _ : Unit => S) U (fun _ => y) := by
    constructor
    · intro p hp
      obtain ⟨c,hc,M,h⟩ := hy.tail p hp
      exact ⟨c,hc,M,h.mono (fun _ h _ => h)⟩
    · intro z hz c hc M hM
      exact (hy.small z hz c hc M hM).mono (fun _ h _ => h)
  exact {
    cont z hz := Metric.tendsto_nhds.mpr fun ε hε =>
      (h.cont_dist hz (half_pos hε)).mono fun _ h => (h ()).trans_lt (half_lt_self hε)
    bounded p hp :=
      let ⟨_,h⟩ := h.bound_dist hp
      ⟨_,h.mono (fun _ h => h ())⟩
  }

end OAI.NumberTheory.Langlands.Jensen
