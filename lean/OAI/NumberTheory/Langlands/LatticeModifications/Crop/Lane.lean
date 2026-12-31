module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep
public import OAI.NumberTheory.Langlands.WaveChoir

/-!
# Ingredients for assay assembly

A posture backs up a warm shell pair by agreement tests. It has a
straight variant to allow shell paths that haven't gone through
`Holds`: directly use `Bounds` on the played paths. This allows also
the token to merely see the actual sample.

`Lane.Valid` is the per-job condition for working an assay. The pool
represents all warm and variant choices to be used simultaneously.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open EN Traj

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Straight pair from a played path. -/
def straight (E : Env p ι) (z : Traj p ι) (t s : ℝ) : E.WarmPair :=
  ⟨E.path z.M t, E.path z.M s, 0⟩

structure Pose (m : Micro) (G t s : ℝ)
    (E : Env p ι) (x : E.WarmPair) (z : Traj p ι) : Prop where
  sane : z.Sane
  bounded : z.Bounded m.coarse
  experiment : E.Holds m z x G t s ∨ ∃ y : Traj p ι,
    y.Sane ∧ y.Bounded m.coarse ∧ y.See z 1 t ∧
    E.Bounds y t ∧ E.Bounds y s ∧ x = straight E y t s

variable {K : LabelKit} {G : Geo K} {R : RateAtlas K}
    {Leg : Type} [Fintype Leg] {clk : ClockData Leg} {h : Chassis clk}

structure Lane (P : Pool) (j : LeafJob h) (p : Nat.Primes) where
  loft : j.Loft p
  seat : P.X → loft.Seat
  route : P.Token → j.Route p

namespace Lane

variable {P : Pool} {j : LeafJob h} (l : Lane P j p)

abbrev correction (x : P.X) := l.loft.correction (l.seat x)

abbrev light (q : Choir R G p) (a : Tuner) (k : P.Token) :=
  (q.vibe a (l.route k)).voltage j.x

def Warm (x : P.X) : Prop :=
  ∀ r, ∃ z, (l.loft.env r).Holds j.m z (l.seat x r) (j.m.offsets (P.H x))
    (j.amp * j.m.long (P.H x)) (j.amp * j.m.short (P.H x))

structure Valid (i : Ink P G) (q : Choir R G p) : Prop where
  pose {x k} : P.admits x k → ∀ r,
    Pose j.m (j.m.offsets (P.H x))
      (j.amp * j.m.long (P.H x)) (j.amp * j.m.short (P.H x))
      (l.loft.env r) (l.seat x r) (l.route k r)
  upper (r) : i.bright (fun x =>
    repeated ((l.loft.env r).read (q.model (j.rate r)) (l.seat x r).upper))
  lower (r) : i.bright (fun x =>
    repeated ((l.loft.env r).read (q.model (j.rate r)) (l.seat x r).lower))
  affine {z} : P.path z → l.loft.Affine (fun s => l.seat (z s))
  tiny {t x y} : P.tiny t x y →
    l.Warm x ∧ l.Warm y ∧ l.loft.Tiny (P.H x) t (l.seat x) (l.seat y)

end Lane

structure Numbers (j : LeafJob h) : Prop where
  massive : Massive j.m
  amp : j.amp ≤ 1
  sum : ∑ r, j.wt r ≤ j.m.lg ^ 6

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
