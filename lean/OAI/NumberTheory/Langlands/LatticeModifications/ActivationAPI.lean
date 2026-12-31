module

public import OAI.NumberTheory.Langlands.LatticeModifications.Traj.Bracket
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Patch

/-!
# Shell activation API

Paper 4, `shell:cal`, `shell:active` and short tests in `rates`.
This file is the specification, not the proof.
-/

@[expose] public section

noncomputable section

open Real Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Traj Compression Digit EN Period ArithmeticIntersections.Meters

/-- Patch input tolerance for the shell experiments. -/
def Micro.smoke (m : Micro) : ℝ := exp (-(m.lg ^ 4))

lemma Micro.smoke_pos (m : Micro) : 0 < m.smoke := exp_pos _

positivity_by Micro.smoke _ using Micro.smoke_pos

section

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Geo finiteKit} {M : Lab finiteKit}

/-- Activated shell laws for fixed message and bounds. -/
structure ShellLaws (m : Micro) (K : ℝ) (P : PhysicalModel p H)
    (w : ℝ) (z : Msg ι Unit M) : Prop extends PlayLaws ι P w where
  ripe : RipeAt m K z
  -- Basis and bounds
  disp : z.disp H w ∈ Set.Icc (m.lg ^ 4) (m.lg ^ 11)
  thick_base {E : Env p ι} (h : E.Thick K) : |E.base| ≤ m.lg ^ 12
  mean {T : Traj p ι} (h : T.Bounded K) : |T.mean| ≤ m.lg ^ 13
  -- Played paths
  played_zero {T : Traj p ι} (h : T.Bounded K) : played P z T.Λ T.M 0 = 0
  radial {T : Traj p ι} (h : T.Bounded K) {t r : ℝ} (ht : 0 ≤ t) (hr : r ∈ Set.Icc 0 1) :
    dist (played P z T.Λ T.M (r*t)) (interp 0 (played P z T.Λ T.M t) r) ≤
      m.soot * (r*t) * √w
  norm_sq {T : Traj p ι} (h : T.Bounded K) {t : ℝ} (ht : 0 ≤ t) :
    |dist (played P z T.Λ T.M t) 0 ^ 2 - (z.disp H w + T.mean) * t ^ 2 * w| ≤
      m.soot * t ^ 2 * w
  played_cost {T : Traj p ι} (h : T.Bounded K) {t : ℝ} (ht : 0 ≤ t)
      {E : Env p ι} (b : E.Bounds T t) :
    cost z E.dest t (E.point P T.M t) ≤ m.soot * t * w
  played_red {T : Traj p ι} (h : T.Bounded K) {t : ℝ} (ht : 0 ≤ t)
      {E : Env p ι} (b : E.Bounds T t) :
    red z E.dest t (E.point P T.M t) ≤ m.lg ^ 120 * t * √w
  step_lower {T : Traj p ι} (h : T.Bounded K) {t : ℝ} (ht : 0 ≤ t)
      {s} (hs : z.smooth = some s) (i j : ℤ) (hij : |s.scale.step (j-i)| ≤ 1) :
    (speed H w s.scale * |s.scale.step (j-i)| -
      2 * thermalC * (s.scale.d.val * s.scale.step (j-i)) ^ 2 - m.soot) * t * √w ≤
    dist (played P (z.step s i) T.Λ T.M t) (played P (z.step s j) T.Λ T.M t)
  step_upper {T : Traj p ι} (h : T.Bounded K) {t : ℝ} (ht : 0 ≤ t)
      {s} (hs : z.smooth = some s) (i j : ℤ) :
    dist (played P (z.step s i) T.Λ T.M t) (played P (z.step s j) T.Λ T.M t) ≤
    speed H w s.scale * |s.scale.step (j-i)| * t * √w
  -- Endpoints
  fit_cost {E : Env p ι} {lo hi} (b : E.Bracket K lo hi)
      {t x} (h : E.Fits lo hi t x) :
    cost z E.dest t (E.read P x) ≤ m.soot * t * w
  fit_red {E : Env p ι} {lo hi} (b : E.Bracket K lo hi)
      {t x} (h : E.Fits lo hi t x) :
    red z E.dest t (E.read P x) ≤ m.lg ^ 120 * t * √w
  fit_norm {E : Env p ι} {lo hi} (b : E.Bracket K lo hi)
      {t x} (h : E.Fits lo hi t x) :
    |dist (E.run P z t x) 0 ^ 2 -
      ((z.disp H w - E.base) * t ^ 2 + E.geom.dSq x E.geom.std) * w| ≤
      m.soot * t ^ 2 * w
  fit_bound {E : Env p ι} {lo hi} (b : E.Bracket K lo hi)
      {t x} (h : E.Fits lo hi t x) :
    dist (E.run P z t x) 0 ^ 2 ≤ (z.disp H w - E.base + Fr.rate E.g hi + m.soot) * t ^ 2 * w
  fit_norm_le {E : Env p ι} {lo hi} (b : E.Bracket K lo hi)
      {t x} (h : E.Fits lo hi t x) :
    dist (E.run P z t x) 0 ^ 2 ≤ m.lg ^ 14 * t ^ 2 * w
  fit_pair {E : Env p ι} {lo hi} (b : E.Bracket K lo hi)
      {t s x y} (h : E.Fits lo hi t x) (k : E.Fits lo hi s y) :
    |dist (E.run P z t x) (E.run P z s y) ^ 2 -
      ((z.disp H w - E.base) * (t-s) ^ 2 + E.geom.dSq x y) * w| ≤
      m.soot * (max t s) ^ 2 * w
  fit_chord_cost {E : Env p ι} {lo hi} (b : E.Bracket K lo hi)
      {t s x y} (h : E.Fits lo hi t x) (k : E.Fits lo hi s y)
      {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    let u := (1-r)*t + r*s
    cost z E.dest u (interp (E.read P x) (E.read P y) r) ≤ m.soot * u * w

/-- Comparisons not requiring a large microscope. -/
structure ShellMoves (P : PhysicalModel p H) (w : ℝ) (z : Msg ι Unit M) : Prop
    extends PlayLaws ι P w where
  valid_msg : z.Valid
  -- Warp
  see_eq {T T' : Traj p ι} (hs : StepOn T.M (slit p)) (hs' : StepOn T'.M (slit p))
      {t} (ht : 0 ≤ t) (h : T.See T' 1 t) :
    played P z T.Λ T.M t = played P z T'.Λ T'.M t
  transport {T T' : Traj p ι} (hs : StepOn T.M (slit p)) (hs' : StepOn T'.M (slit p))
      {t} (ht : 0 ≤ t) {g} (h : T.See T' g t)
      {ε : ℝ} (pos : 0 ≤ ε) (small : ε ≤ 1/2) (near : NearId z.σ (lin g) ε) :
    dist (played P z T.Λ T.M t) (played P (z.push (lin g) (.refl Unit)) T'.Λ T'.M t) ≤
      realC * dimCost ι * ε ^ (1 / 16 : ℝ) * t * √w
  -- Raw shell and compression
  read_lon (E : Env p ι) {x} (h : E.geom.valid x) :
    EN.lon (E.read P x) = w * E.geom.cost x
  read_pair (E : Env p ι) {x y} (h : E.geom.valid x) (k : E.geom.valid y) :
    dist (E.read P x) (E.read P y) ^ 2 = w * E.geom.dSq x y
  read_norm (E : Env p ι) {x} (h : E.geom.valid x) :
    dist (E.read P x) 0 ^ 2 = w * E.geom.dSq x E.geom.std
  read_ok (E : Env p ι) {t x} (ht : 0 ≤ t) (h : E.geom.Window 0 t x) :
    OK w z E.dest t (E.read P x)
  dist_run (E : Env p ι) {t x y} (ht : 0 ≤ t)
      (h : E.geom.Window 0 t x) (k : E.geom.Window 0 t y) :
    dist (E.run P z t x) (E.run P z t y) ^ 2 ≤ w * E.geom.dSq x y
  warm {K} {E : Env p ι} {T x G t s} (h : E.HoldsAt K T x G t s) :
    dist (E.run P z t x.upper) (played P z T.Λ T.M t) ≤ G * √w

end

/-- Sufficiently large microscopes. -/
structure Fired (m : Micro) : Prop where
  shell {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
      {H : Geo finiteKit} {M K} {P : PhysicalModel p H} {w} {z : Msg ι Unit M}
      (hP : Player P w) (hz : RipeAt m K z) : ShellLaws m K P w z
  patch {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
      {M K} {z : Msg ι Unit M} (hz : RipeAt m K z)
      {E : Env p ι} (ok : E.Ok) (h : E.Thick K) :
    Patch z E.dest (100*K) (m.lg ^ 220) m.smoke

class ShellAPI : Prop where
  fire : ∀ᶠ m in comap Micro.M atTop, Fired m
  moves {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
      {H : Geo finiteKit} {M} {P : PhysicalModel p H} {w} {z : Msg ι Unit M}
      (hP : Player P w) (hz : z.Valid) : ShellMoves P w z

lemma Player.moves [ShellAPI] {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Geo finiteKit} {M} {P : PhysicalModel p H} {w} {z : Msg ι Unit M}
    (h : Player P w) (hz : z.Valid) :
    ShellMoves P w z := ShellAPI.moves h hz

end OAI.NumberTheory.Langlands.LatticeModifications
