module

public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI
import OAI.NumberTheory.Langlands.Fr.Clear

/-!
# Shell length and calibration

Calibrated length of activated points and warm endpoints.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Traj Compression Digit EN Period ArithmeticIntersections.Meters

/-- Two base-level calibration inputs. -/
class ShellBaseAPI : Prop where
  log_vol {ι : Type} [Fintype ι] [DecidableEq ι] (Λ : Period ι) :
    Real.log Λ.ml.vol = Λ.logVol
  vol_pos {ι : Type} [Fintype ι] [DecidableEq ι] (Λ : Period ι) :
    0 < Λ.ml.vol
  rate {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
      (E : Env p ι) (N : ℝ → Fr p ι) :
    Fr.rate E.g N = Fr.height N + ld E.g

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Geo finiteKit} {M : Lab finiteKit}

omit [DecidableEq ι] in
/-- Corrected length per unit rate, duration one, height zero. -/
def Compression.Msg.net (z : Msg ι Unit M) (H : Geo finiteKit) (w : ℝ) : ℝ :=
  z.weight + Fintype.card ι * cLen H w

variable [ShellBaseAPI]
variable {T : Traj p ι} {t : ℝ} {P : PhysicalModel p H} {w : ℝ} {z : Msg ι Unit M}

namespace Traj.Env

variable (E : Env p ι)

lemma log_vol : Real.log E.dest.J.vol = -E.base := by
  rw [base, neg_neg]
  exact ShellBaseAPI.log_vol (E.Λ.atP E.g)

lemma vol_pos : 0 < E.dest.J.vol := ShellBaseAPI.vol_pos (E.Λ.atP E.g)

lemma volumeTerm_eq (hz : z.Valid) :
    volumeTerm z E.dest.J = z.weight - E.base := by
  rw [volumeTerm, Real.log_div E.vol_pos.ne', E.log_vol,
    Real.log_prod (by exact fun i _ => (hz.pos i).ne'), Msg.weight, Finset.sum_neg_distrib]
  · ring
  · exact (Finset.prod_pos (fun i _ => hz.pos i)).ne'

lemma backLen_eq (hz : z.Valid) :
    backLen H w z E.dest.J = z.net H w - E.base := by
  rw [backLen, E.volumeTerm_eq hz, Msg.net]
  ring

lemma cal_eq (hz : z.Valid) :
    cal H w z E.dest = z.disp H w - E.base := by
  rw [cal, E.volumeTerm_eq hz, Msg.disp]
  ring

lemma rate_eq (h : E.Λ = T.Λ) : Fr.rate E.g T.M = T.mean + E.base := by
  rw [ShellBaseAPI.rate, mean, base, h, logVol_atP, offVol]
  ring

lemma rate_log (h : E.Λ = T.Λ) :
    Fr.rate E.g T.M = T.mean - Real.log E.dest.J.vol := by
  rw [E.rate_eq h, E.log_vol, sub_neg_eq_add]

end Traj.Env

variable {E : Env p ι}

lemma PlayLaws.calLen_point (h : PlayLaws ι P w) (hz : z.Valid)
    (ht : 0 ≤ t) (e : E.Bounds T t) :
    calLen w z E.dest t (E.point P T.M t) = (z.net H w + T.mean) * t * w := by
  rw [calLen, h.lon _ ht e.bounds, E.backLen_eq hz, E.rate_eq e.eq]
  ring

variable {m : Micro} {K : ℝ}

lemma ShellMoves.calLen_read (h : ShellMoves P w z) (t : ℝ)
    {x} (hx : E.geom.valid x) :
    calLen w z E.dest t (E.read P x) =
      ((z.net H w - E.base) * t + E.geom.cost x) * w := by
  rw [calLen, h.read_lon E hx, E.backLen_eq h.valid_msg]
  ring

lemma ShellMoves.calPair_read (h : ShellMoves P w z) (s t : ℝ)
    {x y} (hx : E.geom.valid x) (hy : E.geom.valid y) :
    calPair w z E.dest s (E.read P x) t (E.read P y) =
      ((z.disp H w - E.base) * (t - s)^2 + E.geom.dSq x y) * w := by
  rw [calPair, h.read_pair E hx hy, E.cal_eq h.valid_msg]
  ring

lemma ShellLaws.length [RayAPI] (h : ShellLaws m K P w z) (hT : T.Bounded K)
    (ht : 0 ≤ t) :
    |EN.lon (played P z T.Λ T.M t) - (z.net H w + T.mean) * t * w| ≤
      4 * (m.soot * t * w) := by
  have hs : StepOn T.M (slit p) := by
    obtain ⟨_,_,_,_,b,_⟩ := hT
    exact b.step
  obtain ⟨E,e⟩ : ∃ E : Env p ι, E.Bounds T t := by
    obtain ⟨_,b⟩ := (Fr.eventually_bounds 1 hs t).exists
    exact ⟨⟨_,_,_⟩,rfl,b⟩
  rw [← h.calLen_point h.ripe.valid ht e, ← e.eq, h.played_eq _ h.ripe.valid ht e.bounds]
  exact (h.ok E h.ripe.valid ht e.bounds).calib.length.trans
    (mul_le_mul_of_nonneg_left (h.played_cost hT ht e) (by norm_num))

lemma ShellLaws.fit_length [RayAPI] [ShellAPI] (h : ShellLaws m K P w z)
    {lo hi} (b : E.Bracket K lo hi) {x} (hx : E.Fits lo hi t x) :
    |EN.lon (E.run P z t x) - ((z.net H w - E.base) * t + E.geom.cost x) * w| ≤
      4 * (m.soot * t * w) := by
  have a := h.toPlayer.moves h.ripe.valid
  rw [← a.calLen_read _ hx.window.valid]
  exact (a.read_ok _ hx.nonneg hx.window).calib.length.trans
    (mul_le_mul_of_nonneg_left (h.fit_cost b hx) (by norm_num))

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Traj Compression Digit EN Period ArithmeticIntersections.Meters Matrix

/-- API for corresponding digit points after both coordinate and precision changes. -/
class GaugeRefineAPI : Prop where
  point {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {H : Geo finiteKit}
    {P : PhysicalModel p H} {w : ℝ} (h : Player P w)
    (E F : Env p ι) {M N : ℝ → Fr p ι} {t : ℝ} (ht : 0 ≤ t)
    (he : Fr.Bounds E.g E.b M t) (hf : Fr.Bounds F.g F.b N t)
    (d : GL ι ℚ) (ha : E.Λ.Away F.Λ p d)
    (h1 : lat (castQ _ d * E.g) ≤ lat F.g) (h2 : lat F.b ≤ lat (castQ _ d * E.b))
    (hs : Fr.SubTo t (fun u => Fr.rat (castQ _ d) * M u) N)
    (hs' : Fr.SubTo t N (fun u => Fr.rat (castQ _ d) * M u)) :
    Refines F.dest (E.dest.push (lin (E.Λ.trans F.Λ d)) (.refl Unit))
      t (F.point P N t) (E.point P M t)

end OAI.NumberTheory.Langlands.LatticeModifications
