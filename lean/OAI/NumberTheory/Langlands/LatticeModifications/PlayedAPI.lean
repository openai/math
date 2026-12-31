module

public import OAI.NumberTheory.Langlands.LatticeModifications.Played
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.OK
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Refine
public import OAI.NumberTheory.Langlands.Fr.Degree

/-!
# Precision laws for shell experiments

API specification. Paper 4 `shell:row`, `comp:precision`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Period EN Digit Compression ArithmeticIntersections.Meters

/-- Common hypotheses for shell experiments on a physical model. -/
structure Player {p : Nat.Primes} {H : Geo finiteKit} (P : PhysicalModel p H)
    (w : ℝ) : Prop where
  model : P.Valid w
  good : Good H w

namespace Traj.Env

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Same global period; E is finer than F. -/
structure Finer (E F : Env p ι) : Prop where
  eq : E.Λ = F.Λ
  top : lat F.g ≤ lat E.g
  bot : lat E.b ≤ lat F.b

/-- The actual point of the digit path. -/
abbrev point {H : Geo finiteKit} (E : Env p ι) (P : PhysicalModel p H)
    (N : ℝ → Fr p ι) (t : ℝ) : State H E.lab.lab :=
  E.read P (E.path N t)

end Traj.Env

variable {p : Nat.Primes} {H : Geo finiteKit}
open Traj (Env)

section
variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- Laws on one physical model. -/
structure PlayLaws (P : PhysicalModel p H) (w : ℝ) : Prop extends Player P w where
  -- Environment
  valid (E : Env p ι) : E.dest.Valid
  caps (E : Env p ι) {N t} (ht : 0 ≤ t) (h : Fr.Bounds E.g E.b N t) :
    Caps E.lab (E.point P N t) 0 t
  lon (E : Env p ι) {N t} (ht : 0 ≤ t) (h : Fr.Bounds E.g E.b N t) :
    EN.lon (E.point P N t) = t * w * Fr.rate E.g N
  dist_sq (E : Env p ι) {N s t} (hs : 0 ≤ s) (hst : s ≤ t) (h : Fr.Bounds E.g E.b N t) :
    dist (E.point P N t) (E.point P N s) ^ 2 = (t-s) ^ 2 * w * Fr.rate E.g N
  refine_point {E F : Env p ι} (hf : E.Finer F)
      {N t} (ht : 0 ≤ t) (h : Fr.Bounds E.g E.b N t) (h' : Fr.Bounds F.g F.b N t) :
    Refines E.dest F.dest t (E.point P N t) (F.point P N t)
  -- Precision
  played_eq (E : Env p ι) {M} {z : Msg ι Unit M} (hz : z.Valid)
      {N t} (ht : 0 ≤ t) (h : Fr.Bounds E.g E.b N t) :
    played P z E.Λ N t = E.run P z t (E.path N t)
  -- Clock strips and endpoint changes
  dist_played_of_subTo (Λ : Period ι) {M} {z : Msg ι Unit M} (hz : z.Valid)
      {N N' : ℝ → Fr p ι}
      (h : StepOn N (slit p)) (h' : StepOn N' (slit p))
      {t} (ht : 0 ≤ t) (hs : Fr.SubTo t N N') :
    dist (played P z Λ N t) (played P z Λ N' t) ^ 2 ≤
      t ^ 2 * w * (Fr.height N - Fr.height N')

end

/-- API specification for the precision laws. -/
class PlayedAPI : Prop where
  laws (ι : Type) [Fintype ι] [DecidableEq ι] {p : Nat.Primes} {H : Geo finiteKit}
    {P : PhysicalModel p H} {w : ℝ} : Player P w → PlayLaws ι P w

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : PhysicalModel p H} {w : ℝ}

theorem Player.play [PlayedAPI] (h : Player P w) (ι : Type) [Fintype ι] [DecidableEq ι] :
    PlayLaws ι P w := PlayedAPI.laws ι h

theorem PlayLaws.ok (k : PlayLaws ι P w) (E : Env p ι) {M} {z : Msg ι Unit M} (hz : z.Valid)
    {N t} (ht : 0 ≤ t) (h : Fr.Bounds E.g E.b N t) :
    OK w z E.dest t (E.point P N t) :=
  ⟨k.good,hz,k.valid E,k.caps E ht h⟩

end OAI.NumberTheory.Langlands.LatticeModifications
