module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match.Lag
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Shadow
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match.Certificate
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Blind

/-!
# Setting the scalar clock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {γ : ReturnGerm B.P}

variable (hd : IsCover B D) (hg : γ.Good)
variable (read : ReadsAll B) {θ : TimeGroup G} (clock : θ.1 = Multiplicative.ofAdd γ.time)

variable [GermExactAPI]
include read clock

theorem scalar {A : B.R.N} {Y : NC A} (h : Member B.D A Y) {η : ℝ} (he : 0 < η) :
    ∃ c > 0, ∀ z d, 0 < d → d ≤ c * scale z →
      gap ((slow hd hg z).atWin d A Y) ((fast hd hg (z * θ⁻¹)).atWin d A Y) ≤ d * η := by
  have hm := (read.blind_family B.P.scalarMotion.sample h).matching
  obtain ⟨c,hc,match'⟩ := hm η he
  refine ⟨c,hc,fun z d p t => (gap_le_rdist ..).trans ?_⟩
  have w := match' (TimeGroup.scalar z) γ (scalar_selected γ) p t
  rw [ReturnGerm.distance_eq] at w
  have eq : γ.theta B.P.scalarMotion.sample = TimeGroup.scalar θ :=
    Prod.ext clock.symm (Subsingleton.elim ..)
  rw [eq] at w
  change dist (γ.bar _ d (fun _ => turn D A z Y))
    (γ.bar _ d (fun n => turn D A (z * θ⁻¹ * tauBack n) Y)) ≤ _
  simp_rw [h.turn_scalar hd]
  exact w

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {C : B.R.N} (s : Stage B D C)
variable [SpCylAPI]
include s

theorem finite (f : Finset (Probe B D)) {ε} (he : 0 < ε) :
    ∃ c > 0, ∀ z d, 0 < d → d ≤ c * scale z →
      ∃ k, ∀ q ∈ f, lag hd hg θ z q d k < ε := by
  obtain ⟨η,hη,h⟩ := align (γ := γ) s f (half_pos he)
  have e : ∀ᶠ c in 𝓝 (0:ℝ), ∀ q ∈ f, ∀ (z : TimeGroup G), 0 < c * scale z →
      gap ((slow hd hg z).atWin (c * scale z) _ (s.corr 0 q.A q.Y))
        ((fast hd hg (z * θ⁻¹)).atWin (c * scale z) _ (s.corr 0 q.A q.Y)) ≤ c * scale z * η := by
    refine (eventually_all_finset f).mpr fun q _ => ?_
    obtain ⟨c,hc,b⟩ := scalar hd hg read clock (s.scalar 0 q.mem) hη
    filter_upwards [ge_mem_nhds hc] with x hx
    exact fun z hz => b z _ hz (mul_le_mul_of_nonneg_right hx (scale_pos z).le)
  obtain ⟨c,hc,g⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (e.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨c * η, mul_pos hc hη, fun z d p t => ?_⟩
  let P : Pair D γ := ⟨slow hd hg z, fast hd hg (z * θ⁻¹),
    c * scale z, d, mul_pos hc (scale_pos z), p⟩
  rw [mul_right_comm] at t
  obtain ⟨k,hk⟩ := h P t (fun q m => g q m z P.wide)
  refine ⟨k,fun q m => ?_⟩
  rw [lag_eq]
  change 2 * cost P q k < ε
  linarith [hk q m]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match
