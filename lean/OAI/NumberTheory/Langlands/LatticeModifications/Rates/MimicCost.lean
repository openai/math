module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Mimic
public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Cost of mimicking through a warp estimate
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Real Digit Compression ArithmeticIntersections.Meters
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Nat.Primes} {x y : Traj p ι}

private lemma see_fin {x y : Traj p ι} (h : x.Λ.fin = y.Λ.fin) (hm : x.M = y.M) (d : ℝ) :
    x.See y (x.Λ.trans y.Λ 1) d := by
  refine ⟨1, ⟨fun q _ _ => by rw [h]; simp, ?_, ?_⟩, rfl⟩
  · rw [hm]
    exact (Traj.Warp.refl y d).sub
  · rw [hm]
    exact (Traj.Warp.refl y d).sup

variable {S : Type*} [PseudoMetricSpace S]

public theorem Mimic.cost {d ε r : ℝ} (hr : 0 ≤ r)
    (f : Traj p ι → S)
    (hs : ∀ {x y : Traj p ι}, StepOn x.M (slit p) → StepOn y.M (slit p) →
      ∀ {g}, x.See y g d → ‖g.val - 1‖ ≤ ε → dist (f x) (f y) ≤ r)
    (hc : ∀ {x y : Traj p ι}, StepOn x.M (slit p) → StepOn y.M (slit p) →
      x.Λ = y.Λ → Fr.SubTo d x.M y.M → Fr.height x.M ≤ Fr.height y.M + ε →
      dist (f x) (f y) ≤ r)
    {n} (h : Mimic ε d x y n) (hx : StepOn x.M (slit p)) (hy : StepOn y.M (slit p)) :
    dist (f x) (f y) ≤ n * (3*r) := by
  induction h with
  | see a b => exact (hs hx hy a b).trans (by push_cast; linarith)
  | @change x y e h he =>
    obtain ⟨N,s,a,b,c,d'⟩ := h.strip
    let v := { x with M := N }
    let w := { y with M := N }
    have vw : dist (f v) (f w) ≤ r :=
      hs (x := v) (y := w) s s (see_fin (x := v) (y := w) h.fin rfl d) (h.trans.trans he)
    have vx : dist (f v) (f x) ≤ r :=
      hc s hx rfl (a d) (c.trans (add_le_add le_rfl he))
    have wy : dist (f w) (f y) ≤ r :=
      hc s hy rfl (b d) (d'.trans (add_le_add le_rfl he))
    rw [dist_comm] at vx
    exact (dist_triangle4 _ (f v) (f w) _).trans (by push_cast; linarith)
  | refl => simp
  | symm _ ih => rw [dist_comm]; exact ih hy hx
  | chain _ _ h ih jh =>
    rw [Nat.cast_add, add_mul]
    exact dist_triangle _ _ _ |>.trans (add_le_add (ih hx h) (jh h hy))
  | mono _ h ih => exact (ih hx hy).trans (by gcongr)

variable {H : EN.Geo finiteKit} {P : PhysicalModel p H} {w : ℝ}
  {M : Lab finiteKit} {z : Msg ι Unit M} {d ε : ℝ}

/-- Raw experimental distance bound between trajectories. -/
public theorem Mimic.played_cost (pl : PlayLaws ι P w) (hw : 0 ≤ w) (hz : z.Valid)
    (hd : 0 ≤ d) {r : ℝ} (hr : 0 ≤ r) (he : ε ≤ r^2)
    (hs : ∀ {x y : Traj p ι}, StepOn x.M (slit p) → StepOn y.M (slit p) →
      ∀ {g}, x.See y g d → ‖g.val - 1‖ ≤ ε →
        dist (played P z x.Λ x.M d) (played P z y.Λ y.M d) ≤ r * d * √w)
    {n} (h : Mimic ε d x y n) (hx : StepOn x.M (slit p)) (hy : StepOn y.M (slit p)) :
    dist (played P z x.Λ x.M d) (played P z y.Λ y.M d) ≤ n * (3 * (r * d * √w)) := by
  refine Mimic.cost (by positivity) (fun x => played P z x.Λ x.M d) hs ?_ h hx hy
  intro x y hx hy h sub high
  rw [h]
  apply le_of_sq_le_sq _ (by positivity)
  refine (pl.dist_played_of_subTo _ hz hx hy hd sub).trans ?_
  rw [mul_pow,sq_sqrt hw,mul_pow]
  linear_combination d^2*w * high + d^2*w * he

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
