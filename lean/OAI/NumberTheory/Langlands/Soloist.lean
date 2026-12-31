module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenSlot
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.Voice

/-!
# Soloists

The Vocalist of an arithmetic fiber, at a specified sample. Uses
the evaluation at the *prime itself*, with the physical payload
directly given by the evaluation of the screen.
-/

@[expose] public section
noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen
open EN Arith LatticeModifications Meters

variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K} {N : Sky K B.R}
    (M : Screen B N ((Physical.script T).multi R))
    {p : Nat.Primes}

/-- Physical choir. -/
def choir (e : (B.prime p).Eval) : Choir R (N.fiber e) p where
  model w := Physical.model ((M.slot w).eval e)

variable [GenericKit.{0}] [HaveSys] [LengthComplete B.R.G]
    [SlopeTensor B.R] [NeutralTensor B.R] [(B.prime p).Central]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

/-- The arithmetic Vocalist. -/
def soloist (G : GLift N) (t : Tuner) (s : SkySample (B.prime p) C) :
    Vocalist R p C where
  tuner := t
  geo := N.fiber s.e
  choir := M.choir s.e
  rep := G.soloRep 1 s
  vocal := G.vocal s

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections EN Arith Meters

/-- Arithmetic installation data (one fixed Festival serves all scopes and chips).

No assumptions here on physical validity; the fields are data, with numeric estimate on
`lam` to supply gears everywhere. For the primary closures at one prime (`Fleet.Rigorous`
and calibration) see `Ready`. Cross-prime and arithmetic coherence properties
should be imposed separately. -/
structure Festival (B : Base) (T : PlaceTower) {K : LabelKit} (R : RateAtlas K)
    [HaveSys] [LengthComplete B.R.G] where
  sky : Sky K B.R
  lift : GLift sky
  screen : Sky.Screen B sky ((Physical.script T).multi R)
  tuner : Tuner
  lam : Micro → ℝ
  lam_pos : ∀ m, 0 < lam m
  lam_bdd : ∃ c, 0 < c ∧ ∀ m, lam m ∈ Set.Icc c c⁻¹

namespace Festival

variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    [HaveSys] [LengthComplete B.R.G] (f : Festival B T R) {p : Nat.Primes}

/-- The common gears. -/
abbrev gears {Leg : Type} {c : ClockData Leg} (h : Chassis c) : Gears where
  g := h.g
  haar := h.haar
  haar_pos := h.haar_pos
  lam := f.lam
  lam_pos := f.lam_pos
  lam_bdd := f.lam_bdd

abbrev choir (e : (B.prime p).Eval) := f.screen.choir e

open Compression

/-- Speed calibration. -/
structure Calibrated (p : Nat.Primes) : Prop where
  lam (w : PosReal) (m : Micro) :
    speed (f.sky.gen.pull (R w)) w (f.tuner.scale m) = f.lam m
  thermal (w : PosReal) (e : (B.prime p).Eval) :
    SameConstants (f.sky.gen.pull (R w)) ((f.sky.fiber e).pull (R w)) w w
  gen (w : PosReal) : Compression.Good (f.sky.gen.pull (R w)) w
  choir (e : (B.prime p).Eval) : (f.choir e).Valid

lemma Calibrated.lam_fiber {f : Festival B T R} (h : f.Calibrated p)
    (e : (B.prime p).Eval) (w : PosReal) (m : Micro) :
    speed ((f.sky.fiber e).pull (R w)) w (f.tuner.scale m) = f.lam m := by
  rw [← (h.thermal w e).speed_eq, h.lam]

variable [NeutralTensor B.R] [GenericKit.{0}] [SlopeTensor B.R]

abbrev rep := f.lift.rep

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

abbrev soloist [(B.prime p).Central] (s : SkySample (B.prime p) C) :=
  f.screen.soloist f.lift f.tuner s

variable [VelocityKit.{0}]

/-- The fleet admitting actual samples (ones landing in actual forms). -/
def fleet (p : Nat.Primes) [(B.prime p).Central] : Fleet R p where
  tuner := f.tuner
  lam := f.lam
  lam_pos := f.lam_pos
  lam_bdd := f.lam_bdd
  has {C} _ _ _ _ _ _ _ D :=
    ∃ (_ : Subsingleton (Eval C)) (s : SkySample (B.prime p) C),
      s.Actual ∧ (f.soloist s).vox = D

lemma has_soloist [(B.prime p).Central] (s : SkySample (B.prime p) C) (h : s.Actual) :
    (f.fleet p).has (f.soloist s).vox :=
  ⟨inferInstance, s, h, rfl⟩

/-- Correctness conditions at one prime, for all actual samples.
Gives legitimacy of asymptotic laws closed on rigorous fleets. -/
structure Ready (p : Nat.Primes) [(B.prime p).Central] : Prop where
  calibrated : f.Calibrated p
  rigorous : (f.fleet p).Rigorous
  member {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
      (s : SkySample (B.prime p) C) :
      s.Actual → (f.fleet p).Member (f.soloist s)

end Festival
end OAI.NumberTheory.Langlands.LatticeModifications
