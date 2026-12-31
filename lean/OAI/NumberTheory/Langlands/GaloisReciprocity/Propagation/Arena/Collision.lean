module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Arena.Axis
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Arena.Energy
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import OAI.NumberTheory.Langlands.CAT0Sector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

/-! # Movement of the winner -/

section
open Real WeightMonodromy.LT.Corner
open scoped Ac

namespace Arena
variable {p : Scale} (a : Arena p)

open Finset

namespace Axis
variable {a} {i : Fin p.N} (r : a.Axis i)

theorem norm (x) : dist (r.turn x) 0 ≤ dist x 0 + p.e 800 :=
  (dist_triangle ..).trans (add_le_add (r.contract x 0) r.origin)

theorem norm_sq {x} (hx : dist x 0 ≤ 4) :
    dist (r.turn x) 0 ^ 2 ≤ dist x 0 ^ 2 + p.e 600 := by
  refine (pow_le_pow_left₀ dist_nonneg (r.norm _) 2).trans ?_
  rw [add_sq, add_assoc]
  exact add_le_add le_rfl (by tropical [p.large, hx])

/-- Increase under reflection is at most the product of displacements. -/
theorem increase {x y} (hx : dist x 0 ≤ 4) (hy : dist y 0 ≤ 2) (band : Band p.b y) :
    dist (r.turn x) y ^ 2 ≤
      dist x y ^ 2 + dist x (r.turn x) * dist y (r.turn y) + p.e 600 := by
  have d : dist (r.turn x) y ^ 2 ≤ dist x (r.turn y)^2 + p.e 600 := by
    refine (pow_le_pow_left₀ dist_nonneg ((dist_triangle ..).trans
      (add_le_add (r.contract x (r.turn y)) (r.twice band))) 2).trans ?_
    rw [add_sq, add_assoc]
    have g := dist_triangle x 0 (r.turn y)
    rw [dist_comm 0] at g
    have : dist x (r.turn y) ≤ 7 := by
      linarith only [g, r.norm y, hx, hy, show p.e 800 ≤ 1 by tropical [p.large]]
    exact add_le_add le_rfl (by tropical [p.large, this])
  linear_combination (d + CAT0.quadrilateral x (r.turn x) y (r.turn y) +
    pow_le_pow_left₀ dist_nonneg (r.contract x y) 2 + (p.pos_e 600).le) / 2

def displacement (j) := dist (a.x j) (r.turn (a.x j))

variable [Panel.EvalAPI] [Panel.BookAPI]

theorem displacement_sq (j) :
    r.displacement j ^ 2 ≤ 4*p.ε^2 + 4*a.bad j i + p.e 50 := by
  have left : a.Track j i (a.x j) (a.lowInk j i) :=
    (a.postLow j i).mono (by tropical [p.large])
  have right : a.Track j i (r.turn (a.x j)) (a.red j i) := by
    rw [← r.red]
    exact (r.rep (a.postLow j i)).mono (by tropical [p.large])
  unfold displacement
  have : dist (a.lowInk j i) (a.red j i) ^ 2 ≤ _ := a.response j i
  refine le_trans ?_ (add_le_add this le_rfl)
  exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (track_dist left right)).2

theorem avg_displacement : avg (Iic i) r.displacement ≤ 16 * p.ε := by
  have b : avg (Iio i) r.displacement ≤ 3*p.ε := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) p.ep.le)
    refine sq_avg.trans ((avg_cmp (g := fun j => 4*a.bad j i)
      (add_nonneg (by positivity : 0 ≤ 4*p.ε^2) (p.pos_e 50).le)
      (fun j _ => by linarith only [r.displacement_sq j])).trans ?_)
    rw [avg_mul]
    have d : avg (Iio i) (fun j => a.bad j i) ≤ p.ε ^ 2 := a.pkt.dull_avg i
    have : p.e 50 ≤ p.ε^2 := by tropical [p.large, p.eps]
    linear_combination 4*d + this
  have self : r.displacement i ≤ 5 := by
    refine (dist_triangle _ 0 _).trans ?_
    rw [dist_comm 0]
    linarith only [a.x_norm i, r.norm (a.x i), show p.e 800 ≤ 1 by tropical [p.large]]
  rw [← Iio_insert, avg_insert (by simp : i ∉ Iio i), div_eq_mul_inv]
  have q := mul_le_mul self p.inv (by positivity) (by norm_num)
  linarith only [b, q, p.ep]

theorem movement {c} (h : a.Win (Iic i) c) :
    dist c (r.turn c) ≤ 2^10 * p.ε := by
  have v := h.compare (r.band c) (fun j => r.fee j c) (r.norm_sq h.norm)
    (fun j => dist c (r.turn c) * r.displacement j)
    (fun j _ => r.increase h.norm (a.x_norm j) (a.band_x j))
  rw [avg_mul] at v
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) p.ep.le)
  have : p.e 290 ≤ p.ε^2 := by tropical [p.large, p.eps]
  linear_combination 2*v + 2*(mul_le_mul_of_nonneg_left r.avg_displacement
      (dist_nonneg (x := c) (y := r.turn c))) + 2*this +
    sq_nonneg (dist c (r.turn c) - 16*p.ε) + (2^20-258) * sq_nonneg p.ε

end Axis
end Arena
end

/-! # Collision on the test edges -/

section
open Real WeightMonodromy.LT.Corner
open scoped Ac

namespace Arena
variable {p : Scale} (a : Arena p)

open Finset

private theorem collision {F : Type} [MetricSpace F] [Zero F] [CAT0Cone F]
    (B B' Y U : F)
    (good : p.g / 16 ≤ p.M * pairing B' Y + p.e 39)
    (sign : -p.e 2 ≤ p.M * pairing B U + p.e 39)
    (near : dist B B' ≤ 2^28 * p.ε / √p.M)
    (opp : dist (coneAdd Y U) 0 ≤ 32 * p.ε / √p.M)
    (nb : dist B 0 ≤ 8 / √p.M) (ny : dist Y 0 ≤ 8 / √p.M) : False := by
  have d :
      pairing B' Y + pairing B U ≤
        dist B B' * dist Y 0 + dist (coneAdd Y U) 0 * dist B 0 := by
    have h := (abs_le.mp (abs_pairing_sub_le B B' Y)).1
    have k := pairing_coneAdd_ge Y U B
    rw [pairing_comm Y B, pairing_comm U B] at k
    linear_combination h + k + (abs_le.mp (abs_pairing_le (coneAdd Y U) B)).2
  have bd :
      p.M * (dist B B' * dist Y 0 + dist (coneAdd Y U) 0 * dist B 0) ≤ 2^40 * p.ε := by
    tropical [near, opp, nb, ny, dist_nonneg (x := Y) (y := 0),
      dist_nonneg (x := B) (y := 0), p.ep, p.m]
  have sum := (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg p.M)).trans bd
  have : 2^40*p.ε + p.e 2 + 2*p.e 39 < p.g / 16 := by tropical [p.large, p.slack, p.eps]
  linarith only [good, sign, sum, this]

private theorem size_test {i x} {u : ∀ j, a.Leaf i j}
    (hx : ∀ j, a.Track i j x (u j)) (n : dist x 0 ≤ 4) :
    dist (a.test i (u i)) 0 ≤ 8 / √p.M := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, sq_sqrt (by positivity : 0 ≤ (p.M:ℝ)),
    le_div_iff₀ (by linarith [p.m] : (0:ℝ) < p.M)]
  linarith only [(abs_le.mp (low_norm hx)).2, pow_le_pow_left₀ dist_nonneg n 2,
    show p.e 40 ≤ 1 by tropical [p.large]]

namespace Axis
variable {a} {i : Fin p.N} (r : a.Axis i)

private theorem norm_eq {u} (hu : Band p.b u) :
    dist (a.test i (r.edgeMap i u)) 0 = dist (a.test i u) 0 := by
  simpa only [r.zero, test, crop_zero] using r.iso hu (Band.zero p.bp.le)

private theorem pair_eq {u v} (hu : Band p.b u) (hv : Band p.b v) :
    pairing (a.test i (r.edgeMap i u)) (a.test i (r.edgeMap i v)) =
      pairing (a.test i u) (a.test i v) := by
  rw [pairing, pairing, r.norm_eq hu, r.norm_eq hv, r.iso hu hv]
end Axis

theorem contradiction [Panel.BookAPI] [Panel.EvalAPI] (axes : ∀ i, a.Axis i) : False := by
  obtain ⟨i, c, h, g⟩ := a.step
  choose u hu using h.proxy
  let r := axes i
  have coarse j k : a.Track j k c (u j k) :=
    (hu j k).mono (by tropical [p.large])
  have other j : a.Track j i (r.turn c) (r.edgeMap j (u j i)) :=
    (r.rep (hu j i)).mono (by tropical [p.large])
  have post k : a.Track i k (a.x i) (a.lowInk i k) :=
    (a.postLow i k).mono (by tropical [p.large])
  refine collision (p := p)
    (a.test i (u i i))
    (a.test i (r.edgeMap i (u i i)))
    (a.test i (r.edgeMap i (a.lowInk i i)))
    (a.test i (a.auxInk i i))
    ?_ ?_
    (high_d (u := fun j => u j i) (v := fun j => r.edgeMap j (u j i)) (fun j => coarse j i) other (r.movement h)) ?_
    (a.size_test (coarse i) h.norm) ?_
  · rw [r.pair_eq (hu i i).band (post i).band]
    exact g.trans (low_pair (v := a.lowInk i) (coarse i) post)
  · exact h.sign.trans (low_pair (v := a.auxInk i) (coarse i) (fun k =>
      (a.postAux i k).mono (by tropical [p.large])))
  · rw [r.red]
    exact a.opposition i
  · rw [r.norm_eq (post i).band]
    exact a.size_test (u := a.lowInk i) post ((a.x_norm i).trans (by norm_num))

end Arena
end
