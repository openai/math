module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.CanonicalGauge
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.StableDomains
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LowerContinuity

/-!
# Elliptic energy

Disk price: convexity, compatibility with slice/shift/dial,
lower semicontinuity and comparison.

Cf SweepEstimates.ThermalInput (another application, also uses LevelThreeModel `fee`; Season
there has Laws as prerequisite, so no using it here).
For the common span cf `span_lip`, `Fits.tension_every_iff`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Filter Set
open scoped Topology UpperHalfPlane Cabin Matrix.Norms.Frobenius

namespace Wave

def mast (z : ℍ) := toF * lever (wireRot z.toSL2R)

variable [Mission]

lemma vet_mast (z) : (mast z).det ≠ 0 := by
  rw [mast,Matrix.det_mul]
  exact mul_ne_zero Mission.rotation.toF_det (vet_lever (Mission.rotation.vet_wire _))

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
variable [Cabin]
local notation "N" => ComplexState A t Unit

lemma roll (a b : N) (z) : disk a b z = (pair a b).act (mast z) := by
  rw [disk,pairDisk,mast, StateSpace.act_mul Mission.rotation.toF_det
    (vet_lever (Mission.rotation.vet_wire _)),wire_act]

variable [A.Spry] {a b c d : ComplexState A t Unit}
variable (Q : LevelThreeModel)

def rate : ℝ := Q.g.area.real univ / 4

omit [Digit] [Mission] in
lemma rate_pos : 0 < rate Q := div_pos (water Q.fleet Q.fits) (by norm_num)

omit [Digit] [Mission] in
lemma coast : Coast Q.g Q.p := Heat.Harbor.coast Q.fleet Q.fits

variable {P : PairGauge} (p : Matches P)
include p

omit [Cabin] in
lemma fee (h : Arc a b) :
    StateSpace.House Q.g (Q.mon Bool) (disk a b) ∧
      StateSpace.price Q.p (disk a b) = rate Q * P.H a b := by
  obtain ⟨u,v⟩ := (Mission.fees Q.fleet Q.fits p).disk_fee h _
    (Q.mon_rep Bool) (Depot.reef_cast Q)
  exact ⟨u,v.trans (by unfold rate; ring)⟩

include Q

lemma convex (h : Arc a b) (k : Arc c d) (r : unitInterval) :
    P.H (chord a c r) (chord b d r) ≤ (1-(r:ℝ))*P.H a b + r*P.H c d := by
  obtain ⟨f,f'⟩ := fee Q p h
  obtain ⟨g,g'⟩ := fee Q p k
  apply le_of_mul_le_mul_left _ (rate_pos Q)
  rw [← (fee Q p (domains.arc.convex h k r)).2]
  have e : disk (chord a c r) (chord b d r) =
      fun z => chord (disk a b z) (disk c d z) r := by
    funext z
    rw [roll,roll,roll, ← pair_chord, (StateSpace.isometry_act (vet_mast _)).map_chord]
  rw [e]
  exact (StateSpace.House.convex (coast Q) f g r).2.trans (by rw [f',g']; apply le_of_eq; ring)

lemma dial (h : Arc a b) (s : ℝ) :
    P.H (a.dial s) (b.dial s) = P.H a b := by
  apply mul_left_cancel₀ (rate_pos Q).ne'
  rw [← (fee Q p (domains.arc.dial h s)).2, ← (fee Q p h).2,
    funext (Mission.rotation.disk_dial a b s)]
  exact StateSpace.House.frame (coast Q) (fee Q p h).1.span _ (dialMatrix_det_ne _ _)

lemma rebase (h : Arc a b) (t' : Therm) (e : t'.width = t.width) :
    P.H (a.rebase t') (b.rebase t') = P.H a b := by
  have w : disk (a.rebase t') (b.rebase t') = fun z => (disk a b z).rebase t' := by
    funext z
    rw [roll,roll, ← rebase_pair e.symm, StateSpace.rebase_act e.symm (vet_mast _)]
  apply mul_left_cancel₀ (rate_pos Q).ne'
  rw [← (fee Q p (domains.arc.rebase h t' e)).2, ← (fee Q p h).2,w]
  exact (StateSpace.House.rebase (coast Q) (fee Q p h).1 t' e).2

lemma slice (h : Arc a b) (s : t.Span) :
    P.H (a.sliceLow s) (b.sliceLow s) + P.H (a.sliceHigh s) (b.sliceHigh s) ≤ P.H a b := by
  obtain ⟨l,r⟩ := domains.arc.slice h s
  apply le_of_mul_le_mul_left _ (rate_pos Q)
  rw [mul_add, ← (fee Q p l).2, ← (fee Q p r).2, ← (fee Q p h).2,
    show disk (a.sliceLow s) (b.sliceLow s) = fun z => (disk a b z).sliceLow s by
      funext z; rw [roll,roll, ← sliceLow_pair, StateSpace.sliceLow_act _ (vet_mast _)],
    show disk (a.sliceHigh s) (b.sliceHigh s) = fun z => (disk a b z).sliceHigh s by
      funext z; rw [roll,roll, ← sliceHigh_pair, StateSpace.sliceHigh_act _ (vet_mast _)]]
  exact (StateSpace.House.slice (coast Q) (fee Q p h).1 s).2.2

lemma compare (h : Arc a b) (k : Arc c d) (m : Bool) :
    P.H (down m a c) (down m b d) + P.H (up m a c) (up m b d) ≤ P.H a b + P.H c d := by
  have e : Arc (a.lowOut c) (b.lowOut d) ∧ Arc (a.highOut c) (b.highOut d) :=
    domains.arc.compare h k false
  obtain ⟨l,r⟩ := e
  rw [down_eq,down_eq,up_eq,up_eq,dial Q p l,dial Q p r]
  apply le_of_mul_le_mul_left _ (rate_pos Q)
  rw [mul_add,mul_add, ← (fee Q p l).2, ← (fee Q p r).2, ← (fee Q p h).2, ← (fee Q p k).2,
    show disk (a.lowOut c) (b.lowOut d) = fun z => (disk a b z).lowOut (disk c d z) by
      funext z; rw [roll,roll,roll, ← Frame.low_pair, StateSpace.lowOut_act (vet_mast _)],
    show disk (a.highOut c) (b.highOut d) = fun z => (disk a b z).highOut (disk c d z) by
      funext z; rw [roll,roll,roll, ← Frame.high_pair, StateSpace.highOut_act (vet_mast _)]]
  exact (StateSpace.House.comparison (coast Q) (fee Q p h).1 (fee Q p k).1).2.2

lemma lsc [Keel] [Expo.CostSemicontinuity.{1}] (C : ℝ) :
    LowerSemicontinuousOn (fun u : N × N => P.H u.1 u.2) {u | UnitaryPairBound u.1 u.2 C} := by
  let S := {u : N × N | UnitaryPairBound u.1 u.2 C}
  intro y hy v hv
  change ∀ᶠ z in 𝓝[S] y, v < P.H z.1 z.2
  by_contra h
  obtain ⟨z,l,e⟩ := frequently_iff_seq_forall.mp (frequently_nhdsWithin_iff.mp (not_eventually.mp h))
  let f (u : N × N) := disk u.1 u.2
  let D : Expo Q.p := .shore _ (coast Q)
  obtain ⟨r,hr⟩ := Depth.exists_ge Q.g (10*C).toNNReal
  have span (u) (hu : u ∈ S) : D.Span r (f u) := by
    intro x
    have m := (Keel.mile Q.fleet.toModel Q.fits).local_eq x
    apply (ConformalMetric.pitch_tension (m.mono fun _ => Eq.symm)).mp
    exact (pitch_of_lipschitzOnWith
      (Mission.rotation.bound hu.1 hu.2.1 hu.2.2).2.lipschitzOnWith univ_mem).mono (hr _)
  have cost (u : N × N) (hu : u ∈ S) :=
    fee Q p (show Arc u.1 u.2 from ⟨hu.1,hu.2.1,C,hu.2.2⟩)
  have eqv (u) (hu : u ∈ S) := (StateSpace.House.admissible (cost u hu).1).eqv
  have : Nonempty (ComplexState A t Bool) := ⟨pair y.1 y.2⟩
  have e' : ∀ᶠ n in atTop, rate Q * v < StateSpace.price Q.p (f (z n)) :=
    (Expo.CostSemicontinuity.casts D r tariff.valid (StateSpace.monodromy_mapsTo (Q.mon_rep Bool))).lower
      (f := fun n => f (z n)) (h := f y)
      (fun n => eqv _ (e n).2) (fun n => span _ (e n).2) (eqv _ hy) (span _ hy)
      (fun x => by
        simp only [f,roll]
        exact (StateSpace.isometry_act (vet_mast x)).continuous.continuousAt.tendsto.comp
          ((continuous_pair.tendsto _).comp l))
      _ (lt_of_lt_of_eq ((mul_lt_mul_iff_right₀ (rate_pos Q)).mpr hv) (cost y hy).2.symm)
  obtain ⟨n,hn⟩ := e'.exists
  exact (e n).1 ((mul_lt_mul_iff_right₀ (rate_pos Q)).mp (hn.trans_eq (cost _ (e n).2).2))

omit Q [Mission] in
lemma bound {C : ℝ} (h : UnitaryPairBound a b C) : P.H a b ≤ 8*C^2 := by
  have k : Arc a b := ⟨h.1,h.2.1,C,h.2.2⟩
  obtain ⟨D,M⟩ := formulas.su k.2.2 tariff
  rw [match_H p k tariff M.bill]
  have e (z : ℂ) (hz : ‖z‖ = 1) (w : Velocity special (l 1 1 z)) :
      D.p (suCoord (l 1 1 z)) (suCoord (l 1 1 z)) ≤ (C*2)^2 := by
    obtain ⟨_,h0,hm,hd⟩ := w
    refine (M.square_le h0 hd hm (h.2.2.tilt_path h0 hd hm)).trans ?_
    have := h.2.2.1
    gcongr
    rw [← l_lift]
    exact (Boom.pull_bound z).trans (by rw [hz, mul_one])
  exact (D.bill_le _ _).trans ((add_le_add (e 1 (by simp) test_su.1)
    (e Complex.I (by simp) test_su.2)).trans (by apply le_of_eq; ring))

end Wave
end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
