module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rescaling between window readings

Comparing trials including variable arguments.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
open Filter Topology

variable {C : Ac.{0}} [Tensor C] {S T : WireSys C}

/-- The `T` reading simulates the `S` reading via `f` at time/rank scale `r`. -/
structure Warp (p : ℝ → WinRead S) (q : ℝ → WinRead T)
    (f : ∀ {X}, S.pred X → T.pred X) (r : ℝ) : Prop where
  pos : 0 < r
  val (d : ℝ) {X} {V : C → Type} {I : Type} (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → S.pred Y) (a : I → ℝ) :
    (q (r*d)).val t (fun i => f (x i)) (fun i => r * a i) = r * (p d).val t x a

namespace Warp

variable {p : ℝ → WinRead S} {q : ℝ → WinRead T}
  {f : ∀ {X}, S.pred X → T.pred X} {r : ℝ} {X : C}

theorem dist_sp (h : Warp p q f r) (d) (x y : S.pred X) :
    dist ((q (r*d)).sp (f x)) ((q (r*d)).sp (f y)) =
      r * dist ((p d).sp x) ((p d).sp y) := by
  have hs := h.val d (.sup (.cut x) (.cut y)) id (id : ℝ → ℝ)
  have hi := h.val d (.inf (.cut x) (.cut y)) id (id : ℝ → ℝ)
  change rdist _ _ = r * rdist _ _
  rw [rdist_eq, rdist_eq, mul_sub]
  exact congrArg₂ (· - ·) hs hi

theorem div_dist (h : Warp p q f r) (d) (x y : S.pred X) :
    dist ((q d).sp (f x)) ((q d).sp (f y)) / d =
      dist ((p (d/r)).sp x) ((p (d/r)).sp y) / (d/r) := by
  have e := h.dist_sp (d/r) x y
  rw [mul_div_cancel₀ _ h.pos.ne'] at e
  rw [e, mul_comm, div_div_eq_mul_div]

theorem send (h : Warp p q f r) {x y : S.pred X} (hxy : Matches p x y) :
    Matches q (f x) (f y) := by
  have ht : Tendsto (· / r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      ((continuous_id'.div_const r).tendsto 0).mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin fun _ ht => div_pos ht h.pos⟩
  exact (hxy.comp ht).congr fun d => (h.div_dist d x y).symm

/-- Short-window matching becomes a statement at a fixed window
as the scale tends to infinity. -/
theorem tendsto_sp {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l atTop) {f : ι → ∀ {X}, S.pred X → T.pred X}
    (h : ∀ i, Warp p q (f i) (r i)) {x y : S.pred X} (hxy : Matches p x y)
    {z : T.pred X} (e : ∀ i, f i y = z)
    {d : ℝ} (hd : (q d).Good d) :
    Tendsto (fun i => (q d).sp (f i x)) l (𝓝 ((q d).sp z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  rcases le_or_gt d 0 with h0|h0
  · refine tendsto_const_nhds.congr fun i => le_antisymm dist_nonneg ?_
    simpa only [max_eq_right h0, zero_mul] using hd.dist_sp (f i x) z
  · have ht : Tendsto (fun i => d / r i) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr.const_div_atTop _, .of_forall fun i => div_pos h0 (h i).pos⟩
    rw [← zero_mul d]
    refine ((hxy.comp ht).mul_const d).congr fun i => ?_
    rw [Function.comp_apply, ← (h i).div_dist, e, div_mul_cancel₀ _ h0.ne']

end Warp
end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
