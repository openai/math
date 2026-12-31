module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ripple
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Reading the Y graph at zero
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Filter Topology Peak

namespace Ripple

variable {M G E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma drizzle_origin {p : Bivar} {g : M → Ripple} {m}
    (hp : (g m).Fits p)
    (r : Drizzle M G) {f : G → E} {K}
    (rt : r.In K) (hf : TotallyBounded (f '' K))
    (L : E →L[ℝ] ℂ)
    (approx : ∀ δ, 0 < δ → ∀ᶠ n in atTop,
      (∃ c, Pools g m c (r n)) ∧
      ∀ i, ∃ q, (g ((r n).mask i)).Fits q ∧
        dist (L (f ((r n).center i))) (ev q 0 0) ≤ δ) :
    ev p 0 0 = L (r.av f) := by
  have t := L.continuous.continuousAt.tendsto.comp (r.average rt hf).2
  symm
  rw [← dist_le_zero]
  refine le_of_forall_pos_le_add fun δ pos => ?_
  rw [zero_add]
  apply le_of_tendsto (t.dist tendsto_const_nhds)
  refine (approx δ pos |>.filter_mono (Ultrafilter.of_le _) |>.mono ?_)
  rintro n ⟨⟨c,pool⟩,a⟩
  choose q F e using a
  simp only [Function.comp, Rain.read, map_sum,map_smul]
  rw [pools_origin pool hp F]
  exact (r n).dist_read e


lemma drizzle_balance {p : Bivar} {g : M → Ripple} {m}
    (hp : (g m).Fits p)
    (r : Drizzle M G) {f : G → E} {K}
    (rt : r.In K) (hf : TotallyBounded (f '' K))
    (L : E →L[ℝ] ℂ)
    {X : Dial} {d} (spin : X.Spins d) {inp} {v : X.C.Obj}
    (hin : ∀ z : ℍ, inp z = (X.price z).fare v)
    (discrepancy : ∀ ε, 0 < ε → ∀ᶠ n in atTop,
      (∃ c, Pools g m c (r n)) ∧
      ∀ i, ∃ (s : Score) (k : Key) (η : ℝ), k.OK ∧ s.OK k inp η ∧ 0 ≤ η ∧ η ≤ ε ∧
        ev s.X 0 0 = L (f ((r n).center i)) ∧ (g ((r n).mask i)).Fits s.Y) :
    ev p 0 0 = L (r.av f) := by
  apply drizzle_origin hp r rt hf
  intro δ pos
  let μ := (X.price I).mass v
  have nn : 0 ≤ μ := (X.price I).mass_nonneg v
  filter_upwards [discrepancy (δ / (μ+1)) (by positivity)] with n ⟨a,h⟩
  refine ⟨a,fun i => ?_⟩
  obtain ⟨s,k,η,ok,e,pη,le,eq,F⟩ := h i
  refine ⟨_,F,?_⟩
  rw [← eq, dist_eq_norm_sub]
  exact (balance_zero pη ok e spin hin).trans
    ((mul_le_mul_of_nonneg_left (show μ ≤ μ+1 by linarith) pη).trans
      ((le_div_iff₀ (by positivity)).mp le))

end Ripple
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
