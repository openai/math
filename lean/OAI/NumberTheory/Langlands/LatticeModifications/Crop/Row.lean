module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Activate
import OAI.NumberTheory.Langlands.LatticeModifications.WarmBounds
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Messages dressed on a lane
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open EN Traj Real ArithmeticIntersections.Meters Compression

inductive End where
| upper | lower

def End.atPair {α : Type} : End → α → α → α
  | .upper, a, _ => a
  | .lower, _, b => b

variable {p : Nat.Primes}

section

variable {m : Micro} {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Env p ι} {x : E.WarmPair} {z : Traj p ι}
    {H : Geo finiteKit} {P : PhysicalModel p H}
    {M : Lab finiteKit} {a : Msg ι Unit M} {w : ℝ}
    {r : Traj p ι → ℝ → State H M}
    (ok : Tested m P w a r)

private lemma dose' (hm : Massive m)
    {t} {u : State H E.lab.lab}
    (h : OK w a E.dest t u)
    (cost : cost a E.dest t u ≤ m.soot * t * w)
    (red : red a E.dest t u ≤ m.lg^120 * t * √w) :
    Dose m.M w a E.dest t u where
  toOK := h
  fee := cost.trans <| by
    have := h.pos
    have := h.nonneg
    gcongr
    exact hm.soot
  red := red.trans (by growth [hm,h.pos,h.nonneg])

include ok

lemma Tested.dose {G t s} (k : Pose m G t s E x z) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (b : End) :
    Dose m.M w a E.dest (b.atPair t s) (E.read P (b.atPair x.upper x.lower)) := by
  rcases k.experiment with u | ⟨y,_,yb,_,bt,bs,rfl⟩
  · obtain ⟨lo,hi,bk,f,g⟩ := u.fits
    have aux {t v} (h : E.Fits lo hi t v) :=
      dose' (E := E) ok.massive
        (ok.moves.read_ok _ h.nonneg h.window)
        (ok.shell.fit_cost bk h) (ok.shell.fit_red bk h)
    cases b
    · exact aux f
    · exact aux g
  · have aux {t} (ht : 0 ≤ t) (h : E.Bounds y t) :=
      dose' (E := E) ok.massive
        (ok.shell.ok _ ok.moves.valid_msg ht h.bounds)
        (ok.shell.played_cost yb ht h) (ok.shell.played_red yb ht h)
    cases b
    · exact aux ht bt
    · exact aux hs bs

private lemma Tested.pinch {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) {x y}
    (b : E.RawTiny P w x y (m.M^60*h) ((m.M^700)⁻¹*t)) :
    Pinch m.M w h t (E.read P x) (E.read P y) where
  gap := b.dist_le.trans (by growth [ok.massive.hundred,hh,ht,ok.shell.good.pos])
  height := b.lon.trans (by growth [ok.massive.hundred,hh,ht,ok.shell.good.pos])
  depth := b.norm.trans (by growth [ok.massive.hundred,hh,ht,ok.shell.good.pos])

end

variable {K : LabelKit} {G : Geo K} {R : RateAtlas K} {P : Pool}
    {Leg : Type} [Fintype Leg] {clk : ClockData Leg} {h : Chassis clk}
    {j : LeafJob h}

abbrev msg (j : LeafJob h) (a : Tuner) := h.msg a j.m j.l

abbrev RowTest (q : Choir R G p) (a : Tuner) (j : LeafJob h) (r : j.Row) :=
  Tested j.m (q.model (j.rate r)) ↑(j.rate r) (msg j a r)
    (fun z t => (q.sing j.m (msg j a r) z).point t (j.rate r))

def timeScale (j : LeafJob h) (b : End) :=
  j.amp * b.atPair (j.m.M^50) (j.m.M ^ (1/10:ℝ))

def duration (j : LeafJob h) (b : End) (u : ℝ) :=
  b.atPair (j.amp * j.m.long u) (j.amp * j.m.short u)

section
omit [Fintype Leg]

lemma duration_timeScale (j : LeafJob h) (b : End) (u : ℝ) :
    duration j b u = timeScale j b * u := by
  unfold duration timeScale Micro.long Micro.short
  cases b <;> simp [End.atPair, mul_assoc]

lemma timeScale_nonneg (j : LeafJob h) (b : End) :
    0 ≤ timeScale j b := by
  cases b <;> simp only [timeScale, End.atPair] <;> positivity

lemma short_nonneg (j : LeafJob h) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ j.amp * j.m.short u := by unfold Micro.short; positivity

lemma long_nonneg (j : LeafJob h) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ j.amp * j.m.long u := by unfold Micro.long; positivity

end

lemma Numbers.clock (k : Numbers j) (b : End) :
    timeScale j b ≤ j.m.M^51 := by
  cases b <;> simp only [timeScale, End.atPair] <;>
    growth [k.massive.hundred,k.amp,j.amp_pos]

namespace Lane

/-- Ideal states on the message wire. -/
def letter (l : Lane P j p) (q : Choir R G p) (a : Tuner)
    (b : End) (r : j.Row) (x : P.X) :=
  (l.loft.env r).run (q.model (j.rate r)) (msg j a r)
    (duration j b (P.H x))
    (b.atPair (l.seat x r).upper (l.seat x r).lower)

variable {q : Choir R G p} {a : Tuner} {l : Lane P j p} {i : Ink P G} {r : j.Row}

lemma Valid.letter_dye [FiniteAPI] [ReadAPI] [ActAPI]
    (vl : l.Valid i q) (k : Numbers j) (ok : RowTest q a j r) (b) :
    Dye (i.pull (R (j.rate r))) (timeScale j b) (j.rate r) (dyeGoal j.m.M) (l.letter q a b r) := by
  unfold letter Env.run
  simp only [duration_timeScale]
  refine dye_compress k.massive.hundred (timeScale_nonneg ..) (k.clock b) ?_ ?_ ?_
  · cases b
    · exact vl.upper r
    · exact vl.lower r
  · intro x hx
    have hx' := (P.pos hx).le
    obtain ⟨_,hk⟩ := hx
    rw [← duration_timeScale]
    exact ok.dose (vl.pose hk r) (long_nonneg j hx') (short_nonneg j hx') _
  · intro t x y ht
    obtain ⟨wx,wy,tw⟩ := vl.tiny ht
    obtain ⟨_,wx⟩ := wx r
    obtain ⟨_,wy⟩ := wy r
    obtain ⟨hx,_,eq⟩ := P.tiny_level ht
    rw [eq] at wy
    obtain ⟨z,v⟩ := ok.moves.warm_tiny wx wy (tw r)
    apply ok.pinch (P.pos hx) (P.tiny_range ht).1
    cases b
    · exact z
    · exact v

abbrev voice (l : Lane P j p) (q : Choir R G p) (a : Tuner)
    (k : P.Token) (r : j.Row) :=
  (q.sing j.m (msg j a r) (l.route k r))

lemma Valid.letter_chart (vl : l.Valid i q) (k : Numbers j)
    (ok : RowTest q a j r) {x τ} (hx : P.admits x τ) :
    Chart (duration j .upper (P.H x)) (duration j .lower (P.H x))
      (j.rate r * (l.voice q a τ r).variance) ((l.seat x r).moment * j.rate r)
      (j.rate r * slack j.m (P.H x))
      ((l.voice q a τ r).point (duration j .upper (P.H x)) (j.rate r))
      (l.letter q a .upper r x) (l.letter q a .lower r x) := by
  have hp := vl.pose hx r
  have hu := P.pos (x := x) ⟨_,hx⟩
  have vs := ((l.voice q a τ r).take (j.rate r)).ray zero_le_one le_rfl
  have vs' := ok.ray hp.sane hp.bounded zero_le_one le_rfl
  simp only [sub_zero,one_pow,one_mul,RayBeam.take,dist_repeated] at vs vs'
  rw [← vs,vs']
  apply ok.chart hu (short_nonneg j hu.le) _ _ hp
  · gcongr
    growth unfold [Micro.short,Micro.long] [hu,k.massive.hundred]
  · change duration j .upper _ ≤ _
    rw [duration_timeScale]
    exact mul_le_mul_of_nonneg_right (k.clock _) hu.le

end Lane

lemma Ink.scaled (i : Ink P G) {B : Lab K} (v : RayBeam (State G B)) {c : ℝ} (hc : 0 ≤ c) :
    i.bright (fun x => v.point (c * P.H x)) := by
  simpa only [RayBeam.scale, abs_of_nonneg hc] using i.beam (v.scale c)

namespace Lane

/-- Spare beam at one rate in the pullback. -/
def tone (R : RateAtlas K) (G : Geo K) (j : LeafJob h) (r : j.Row) :
    RayBeam (State (G.pull (R (j.rate r))) (j.m.spareLab (j.Axis r))) where
  point t := (j.m.hum (R := R) (G := G) _).point t (j.rate r)
  variance := j.rate r * (j.m.hum (R := R) (G := G) (j.Axis r)).variance
  start := ((j.m.hum (R := R) (G := G) _).take (j.rate r)).start
  ray := ((j.m.hum (R := R) (G := G) _).take (j.rate r)).ray

def cell (l : Lane P j p) (q : Choir R G p) (a : Tuner)
    (b : End) (x : P.X) (r : j.Row) :=
  repeated (l.letter q a b r x ⊗ₑ (tone R G j r).point (duration j b (P.H x)))

variable {q : Choir R G p} {a : Tuner} {l : Lane P j p} {i : Ink P G} {r : j.Row}

lemma Valid.cell_dye [FiniteAPI] [ReadAPI] [ActAPI]
    (vl : l.Valid i q) (k : Numbers j) (ok : RowTest q a j r) (b) :
    Dye i (timeScale j b) (j.rate r) (dyeGoal j.m.M)
      (fun x => l.cell q a b x r) :=
  Dye.repeated <|
    (vl.letter_dye k ok b).tens (fun h => (tone R G j r).point (duration j b h))
      (by simp only [duration_timeScale]; exact Ink.scaled _ _ (timeScale_nonneg ..))

abbrev ray (l : Lane P j p) (q : Choir R G p) (a : Tuner)
    (k : P.Token) (r : j.Row) :=
  (q.vibe a (l.route k)).rowBeam j.x r

def share (l : Lane P j p) (x : P.X) (r : j.Row) :=
  j.amp * ((l.seat x r).moment * j.rate r)

lemma Valid.cell_chart (vl : l.Valid i q) (k : Numbers j)
    (ok : RowTest q a j r) {x τ} (hx : P.admits x τ) :
    Chart (j.m.long (P.H x)) (j.m.short (P.H x))
      (l.ray q a τ r).variance (l.share x r)
      (j.rate r * slack j.m (P.H x))
      ((l.ray q a τ r).point (j.m.long (P.H x)))
      (l.cell q a .upper x r) (l.cell q a .lower x r) := by
  let b := tone R G j r
  have eq : (l.ray q a τ r).variance =
      j.amp^2 * (j.rate r * (l.voice q a τ r).variance + b.variance) := by
    rw [ray, Vibe.rowBeam_variance]
    dsimp only [b, tone]
    rw [← mul_add]
    rfl
  rw [eq, ray, Vibe.rowBeam_point]
  apply Chart.scale j.amp
  have hu := (P.pos (x := x) ⟨_,hx⟩).le
  refine (vl.letter_chart k ok hx).expand (fun t y => repeated (y ⊗ₑ b.point t))
    ?_ b.variance (long_nonneg j hu) (short_nonneg j hu) ?_
  · rw [b.start, zero_tens_zero, repeated_zero]
  · intro t u ht hu' y z
    rw [dist_repeated, dist_tens_sq, b.ray ht hu']

end Lane

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
