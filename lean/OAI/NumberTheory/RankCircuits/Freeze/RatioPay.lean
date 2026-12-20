module

public import OAI.NumberTheory.RankCircuits.Freeze.Arrivals

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square Crystal.Port

set_option synthInstance.maxSize 4096

variable {E : Env} {z : Archive}

namespace Course
variable {s : Slot} {j : ℤˢ} {p : HPrime} (l : Low s) (C : Course z)

/-- A reference price on either pole. -/
@[trop_unfold] def left := baseDensity z.E C.level hor
@[trop_unfold] def right := baseDensity z.E C.level ver

/-- Left after ignition clock change. -/
@[trop_unfold] def cheaper (u : ℝˢ) := C.left * (u / anchorFreq)

@[trop_unfold] def degrees (r : ℝˢ) := 1 / Q 1800 / r

def Limits (E : EC.Env) (r : ℝˢ) : Prop :=
  0 < r ∧ allowance ≺ degrees r ∧ degrees r ≤ roof E

theorem limits_left : Limits z.E C.left := by unfold Limits; trop

theorem limits_right : Limits z.E C.right := by unfold Limits; trop

theorem limits_cheaper {u} (hu : LowFreq u) : Limits z.E (C.cheaper u) := by unfold Limits; trop

include l in
private theorem stop (hp : z.Stop s p) :
    p.num ≤ brim ∧ p.num ≼ anchorFreq / s.a := by
  trop [(z.main.hits_eligible hp).num]

include l

def FitRead (c : ℕˢ) (d e : ℝˢ) (m j : ℤˢ) : Prop :=
  ∀ p : HPrime, z.Stop s p →
  ∀ w, IsLabel z.E w →
  ∀ {K : Obj} (color : ToneSpace z.E ⟶ᵢ K) (v w'),
    Crystal.Port.Ready color v w' p (384*sealDepth) (degrees d) (degrees e)
      (bead v w' C.base c w m j)

theorem cross_read (hj : SmallStep s j) :
    C.FitRead (s:=s) (levelC z.E C.level ver) C.left C.right 1 j := by
  intro p hp w hw K color v w'
  have t := stop l hp
  apply bead_ready _ _ _ _ _ _ _ _ t.1 hw (levelC_dvd ..) (levelC_dvd ..)
    (Or.inl rfl) _ _ C.limits_left.2.2 C.limits_right.2.2
  · trop only
  · trop only [t.2,hj]

theorem slope_read :
    C.FitRead (s:=s) (C.scaled s.a) (C.cheaper s.a) (C.cheaper s.a) 0 1 := by
  intro p hp w hw K color v w'
  have t := stop l hp
  have u := (C.limits_cheaper l.1).2.2
  apply bead_ready _ _ _ _ _ _ _ _ t.1 hw (levelC_dvd ..) (C.admits_scaled l.1).1
    (Or.inr rfl) _ _ u u
  · trop only [l.1]
  · rw [show ((1 : ℤˢ) : ℝˢ) = 1 by standardize; norm_cast]
    trop only [t.2,C.scaled_spec l.1]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Course
