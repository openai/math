module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Cash
public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Digit.ShellAPI

import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.Digit.Geometry.RayGeometry
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.Tits

/-!
# Subtracting two responses

This computes a quote price on an unheated shell experiment.
The possibly very large or small base term cancels exactly.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Traj EN Compression Digit ArithmeticIntersections.Meters

private def payout {X : Type*} [Dist X] [Zero X] (a y : X) :=
  dist 0 y ^ 2 - dist y a ^ 2

section digit
variable {X : Type} [Lattice X] (g : Geometry X) [g.Laws]

private def claimed (k t : ℝ) (x : X) (T : ℝ) (y : X) : ℝ :=
  (k*T^2 + g.dSq y g.std) - (k*(T-t)^2 + g.dSq y x)

private lemma claim_diff {D v : ℝ} {y} (hy : g.Ray D v y)
    {k t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ D/2) {x : X} (hx : g.Window 0 t x) :
    claimed g k t x D (y D) - claimed g k t x (D/2) (y (D/2)) =
      D * (g.cost (x ⊔ y t) + k*t) := by
  rw [sup_comm]
  have hD : 0 ≤ D := by linarith
  have h : D/2 ≤ D := by linarith
  unfold claimed
  rw [g.dSq_comm _ g.std, g.dSq_comm (y (D/2)) g.std, hy.dSq_std ⟨hD,le_rfl⟩,
    hy.dSq_std ⟨ht.trans ht', h⟩]
  linear_combination
    hy.response_sub ht ht' h hx - hy.response_sub ht (ht'.trans h) le_rfl hx

end digit

variable {p : Nat.Primes} [Fr.API p.val] [Digit.ShellAPI]
  {ι : Type} [Fintype ι] [DecidableEq ι] {E : Env p ι}
  {H : Geo finiteKit} {P : PhysicalModel p H}
  {m : Micro} {K : ℝ} {M : Lab finiteKit} {z : Msg ι Unit M}

private theorem shell_payout (hf : ShellLaws m K P 1 z) {q : Quote E}
    {D : ℝ} {x : Traj p ι} (hq : q.Clear K D x) (ht : q.t ≤ D/2) :
    let b := E.run P z q.t q.pay
    let y := played P z x.Λ x.M
    |(payout b (y D) - payout b (y (D/2))) -
      D * (q.fee x + z.disp H 1 * q.t)| ≤ 4 * (m.soot * D^2) := by
  intro b y
  obtain ⟨⟨he,h⟩,lo,hi,br,fit,fD,fH⟩ := hq
  have hD := fD.nonneg
  have h2 : D/2 ≤ D := by linarith
  have hy : E.geom.Ray D _ (E.path x.M) := Fr.path_ray h
  let c t := claimed E.geom (z.disp H 1 - E.base) q.t q.pay t (E.path x.M t)
  have eq : D * (q.fee x + z.disp H 1 * q.t) = c D - c (D/2) := by
    unfold c Quote.fee
    rw [claim_diff E.geom hy fit.nonneg ht fit.window]
    ring
  have est {t} (hq : q.t ≤ t) (hd : t ≤ D) (fy : E.Fits lo hi t (E.path x.M t)) :
      |payout b (y t) - c t| ≤ 2 * (m.soot * D^2) := by
    have ey : y t = E.run P z t (E.path x.M t) := by
      unfold y
      rw [← he]
      exact hf.played_eq E hf.ripe.valid fy.nonneg (h.mono hd)
    have pair := hf.fit_pair br fy fit
    have norm := hf.fit_norm br fy
    simp only [mul_one,max_eq_left hq] at norm pair
    unfold payout b c claimed
    rw [ey,dist_comm 0]
    refine le_trans ?_ (show 2*(m.soot*t^2) ≤ _ by have := fy.nonneg; gcongr)
    rw [sub_sub_sub_comm, two_mul]
    exact (abs_sub ..).trans (add_le_add norm pair)
  rw [eq,sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add (est (ht.trans h2) le_rfl fD) (est ht h2 fH)).trans
    (le_of_eq (by ring)))

omit [Digit.ShellAPI] in
private theorem approx {X : Type*} [MetricSpace X] [Zero X] [CAT0 X] [CompleteSpace X]
    (r : RayBeam X) (b y : X) {t A L : ℝ}
    (ht : 0 < t) (ha : dist 0 b ≤ A) (hl : dist (r.point t) y ≤ L) :
    |2 * t * r.cash b - payout b y| ≤ 2 * A * L + A^2 := by
  have h := beta_near_response (titsEnd r.point) 0 b y ht
  have ray : IsGeoRay r.point := .of_dist _ (fun _ _ => r.dist_eq)
  have rt := ray.titsEnd_ray ht.le
  rw [r.start] at rt
  rw [rt,← RayBeam.cash,response,dist_comm b y,← payout] at h
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * t)] at h
  rw [← abs_of_pos (by positivity : 0 < 2 * t)] at h
  rw [← abs_mul] at h
  rw [abs_of_pos (by positivity : 0 < 2 * t), mul_sub,
    mul_div_cancel₀ _ (by positivity)] at h
  rw [mul_add,mul_div_cancel₀ _ (by positivity),mul_assoc 2 t (_ / t),
    mul_div_cancel₀ _ ht.ne',← mul_assoc] at h
  have := dist_nonneg.trans ha
  refine h.trans ?_
  gcongr

public theorem Quote.cash_bound (hf : ShellLaws m K P 1 z) {q : Quote E}
    {D : ℝ} (hD : 0 < D) {x : Traj p ι} (hq : q.Clear K D x) (ht : q.t ≤ D/2)
    (r : RayBeam (State H M)) {A L : ℝ}
    (ha : dist 0 (E.run P z q.t q.pay) ≤ A)
    (hl : ∀ d, 0 ≤ d → d ≤ D → dist (r.point d) (played P z x.Λ x.M d) ≤ L) :
    D * |r.cash (E.run P z q.t q.pay) - (q.fee x + z.disp H 1 * q.t)| ≤
      2*(2 * A * L + A^2) + 4 * (m.soot * D^2) := by
  have f := approx r _ _ hD ha (hl _ hD.le le_rfl)
  have g := approx r _ _ (half_pos hD) ha (hl _ (by positivity) (by linarith))
  have h := shell_payout hf hq ht
  dsimp only at h
  rw [abs_le] at f g h
  rw [← abs_of_pos hD, ← abs_mul, abs_of_pos hD, abs_le]
  constructor
  · linear_combination f.1 + g.2 + h.1
  · linear_combination f.2 + g.1 + h.2

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
