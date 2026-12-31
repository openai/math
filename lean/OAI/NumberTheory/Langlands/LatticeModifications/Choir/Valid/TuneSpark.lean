module

public import OAI.NumberTheory.Langlands.SparkLantern
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-!
A marked pair of raw-shell readings, at times 0 and H, produces
sparks for a single message throughout harmonic durations.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Choir
open EN Compression Real ArithmeticShtukas.Hum

universe u v
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {Ω : Type v}
variable {K : LabelKit} {R : RateAtlas K} {G : Geo K}
variable {p : Nat.Primes} {Q : Choir R G p}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Lab finiteKit}
variable {m : Micro} {k : ℝ} {z : Msg ι Unit M}
variable {w : PosReal} {r : RackLantern (G.pull (R w)) S}

theorem Valid.spark
    [Rack.MarkGeoAPI.{u,v}] [FiniteAPI] [ThermalAPI] [ActAPI] [SpliceAPI]
    (q : Q.Valid) (hf : Resonant m) (hz : RipeAt m k z)
    {J : JensenTest Ω} {g : Rack.Gens S Ω}
    {H : ℝ} {d : Ω → ℝ} (hd : d ∈ J.h) (hd' : ∀ i, d i ∈ Set.Icc 0 H) (hH : 0 < H)
    {T : Ω → Traj p ι} (hs : ∀ i, (T i).Sane) (hb : ∀ i, (T i).Bounded k)
    {E : Traj.Env p ι} (he : ∀ i, E.Bounds (T i) H)
    (hht : ∀ i i', Fr.height (T i).M = Fr.height (T i').M)
    (ha : r.Bright J g (fun i => E.point (Q.model w) (T i).M 0))
    (hb' : r.Bright J g (fun i => E.point (Q.model w) (T i).M H)) :
    Spark J g d (sparkFee m.soot w) (fun i => r.draw ((Q.sing m z (T i)).point (d i) w)) := by
  have law := hf.shell (q.player w) hz
  have ei i : E.Bounds (T i) (d i) :=
    ⟨(he i).eq, (he i).bounds.mono (hd' i).2⟩
  refine Compression.spark hd hd' hH ?_
    (fun i => law.ok E hz.valid (hd' i).1 (ei i).bounds)
    m.soot_pos (by linarith [hf.small])
    (fun i => law.played_cost (hb i) (hd' i).1 (ei i)) _ (fun i => ?_)
  · apply RackLantern.Bright.segments hd hd' hH.le (fun i => E.point (Q.model w) (T i).M)
      ha hb' √(w.val*Fr.rate E.g (T J.center).M)
    intro i t ht s hst
    have h := congrArg Real.sqrt (law.dist_sq E hst.1 hst.2 ((he i).bounds.mono ht.2))
    rw [sqrt_sq dist_nonneg, mul_assoc, sqrt_mul (sq_nonneg _),
      sqrt_sq (sub_nonneg.mpr hst.2), mul_comm] at h
    rw [dist_comm, h]
    unfold Fr.rate
    rw [hht i J.center]
  · have h := (q.inTune hf hz (hs i) (hb i)).error w (hd' i).1
    rw [dist_comm, ← (he i).eq, law.played_eq E hz.valid (hd' i).1 (ei i).bounds] at h
    exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Choir
