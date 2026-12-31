module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Act
public import OAI.NumberTheory.Langlands.EN.CoolingDefs
public import OAI.NumberTheory.Langlands.EN.LowAll

/-!
# API specification: activation

Paper 4 `heat:activation`, with a direct joint direction.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {K : LabelKit} {H : Geo K} {M : Lab K}

def catPiece (A N M : Lab K) : Piece ((A.prod N).prod M) A :=
  (Piece.fst A N).comp (.fst ..)

def noisePiece (A N M : Lab K) : Piece ((A.prod N).prod M) N :=
  (Piece.snd A N).comp (.fst ..)

def catShift (A : ALab K) (N M : Lab K) : Shift ((A.lab.prod N).prod M) A :=
  ((Shift.reg A).onFst N).onFst M

/-- Activation hypotheses on an input. -/
structure Ready (A N : ALab K) (T : ℝ)
    (x : State H ((A.lab.prod N.lab).prod M)) : Prop where
  nonneg : 0 ≤ T
  low : LowAll x 0
  catalyst : High (catShift A _ _) x T
  noise : High (((Shift.reg N).onSnd A.lab).onFst M) x T

/-- Product activated output at heating time s. -/
noncomputable def result {A N : Lab K} (T : ℝ)
    (x : State H ((A.prod N).prod M)) (s : ℝ) :=
  (anchor H A s ⊗ₑ anchor H N (T - s)) ⊗ₑ extract T x

structure Activation {A N : Lab K} (T : ℝ)
    (x : State H ((A.prod N).prod M)) : Prop where
  nonneg : 0 ≤ deficit T x

  split {s} (hs : T ≤ s) :
    dist ((joint H A N M).ray x s) (result T x s) ≤ 10 * √(T * deficit T x)
  successive :
    dist (cool (noisePiece ..) (heat (catPiece ..) x T) T) (result T x T) ≤
      20 * √(T * deficit T x + T * √(T * deficit T x * rate H M))

class ActAPI : Prop where
  activation {K : LabelKit} {H : Geo K} [Split H] {M : Lab K}
    (A N : ALab K) {T : ℝ} {x : State H ((A.lab.prod N.lab).prod M)} :
    Ready A N T x → Activation T x
  joint_spec {K : LabelKit} (H : Geo K) (A N M : Lab K) {t : ℝ} (ht : 0 ≤ t) :
    (joint H A N M).ray 0 t = (anchor H A t ⊗ₑ anchor H N (-t)) ⊗ₑ 0
  reduced_sq {K : LabelKit} {H : Geo K} {A N M : Lab K}
    {T : ℝ} (ht : 0 ≤ T) (x : State H ((A.prod N).prod M)) :
    reduced T x ^ 2 = dist x 0 ^ 2 - T * lon x + T^2 * rate H M / 4 + T * deficit T x

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
