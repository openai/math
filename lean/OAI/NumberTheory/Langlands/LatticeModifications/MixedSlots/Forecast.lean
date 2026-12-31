module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Ignite
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.SweepBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.TailInvariant
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Still
import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Hangar

/-!
# Beacons to activation

The scanner and echo invariance make the ordinary coverage gauge
into price plate weather. Thus ignition applies.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene Campaign Trial Sampling _root_.Topology

lemma Piece.soft (w : Piece l) (s : w.Face) : (w.sheet s).Soft := by
  intro d x g
  refine eventually_all.mpr fun i => ?_
  filter_upwards [((continuous_apply i).tendsto g).eventually
      ((w.quake i.1 i.2).local_shift (x i) (g i) d)]
    with h hh
  exact hh.box

/-- Reindex inside an event. -/
private lemma focus {J : Type} (V : UFrame J) {p : J → Prop} (h : ∀ᶠ j in V.f, p j) :
    ∃ g : J → J, Tendsto g V.f V.f ∧ ∀ j, p (g j) := by
  classical
  obtain ⟨j, hj⟩ := h.exists
  refine ⟨fun i => if p i then i else j, tendsto_id.congr' ?_, fun i => ?_⟩
  · exact h.mono fun _ hp => (ite_eq_left hp).symm
  · dsimp only; split <;> assumption

namespace Audition

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {a : Trial w} {f : Fleet R p} (hf : f.Rigorous) (x : Audition a f)
  [HaveTrajectory] [ShellAPI]

include hf

lemma chime :
    ∀ᶠ i in a.U.f, ∀ y z : a.Pose i, a.Echo y z →
      x.capsule.cut i z = x.capsule.cut i y := by
  filter_upwards [eventually_all.mpr fun b => Chisel.ordered (a.valid_r b)]
    with i st y z echo
  have choir := (hf.consistent (x.has i)).choir
  apply Weaver.tuck_congr
  intro b _
  obtain ⟨g, offset, strings, blur⟩ := echo b
  refine Eq.trans ?_ ((a.r b).cut_remark choir _ _ _ (st b) _ g)
  refine (a.r b).cut_inFilm choir _ _ _ (st b) ⟨fun j => ?_, offset⟩
  exact FieldSetup.Scope.Quake.Pair.inFilm_blur (strings j)
    ((blur j).imp fun _ e => e.symm)

variable [Serre.Available.{0}] (t : x.Tuneful)

lemma weather [BeaconAPI.{0}] (scan : x.Scanner) :
    Weather (x.book t).surface := by
  have := a.ci
  intro z s H hp E c hc miss
  obtain ⟨V, b⟩ := BeaconAPI.exists_beacon x.capsule a.viewport t.valid z H hp
  obtain ⟨lo, lt, bad⟩ := b.fails miss hc
  obtain ⟨g, tend, all⟩ := focus V bad
  choose y mem low using all
  have pr : Tendsto (fun i => (g i).1) _ _ := b.proj.comp tend
  let q : Squall a s :=
    { J := x.capsule.Dials a.viewport
      V := V
      i := _
      tends := pr
      rain := fun j => x.capsule.ray a.viewport H (g j)
      nonneg := (tend.eventually (b.range hp.le)).mono fun _ h y => (h y).1
      chime := by
        filter_upwards [pr.eventually (chime hf x)] with i h y z echo
        unfold Capsule.ray Capsule.scan
        apply congrArg
        funext r
        unfold Capsule.rainCost
        rw [h y z echo]
      prints := by
        intro n ε he
        suffices h : ∀ᶠ j in V.f, a.Prints s n ε (x.capsule.ray a.viewport H j) from
          tend.eventually h
        refine b.follows fun α ha => ?_
        exact scan s (1 * H) (mul_pos zero_lt_one hp) n ε he α ha
      x := y }
  have width (i) (d : ℝ) : a.viewport.width i * d = d := one_mul _
  refine ⟨q, ?_, mem, lo, lt, .of_forall fun i => (low i).le.trans (width ..).le⟩
  intro S d le hit c lt
  exact (tend.eventually (b.high hit le lt)).mono fun _ h _ m =>
    (width ..).ge.trans (h _ m)

lemma hot [BeaconAPI.{0}] [MatchAPI] [RippleAPI.{0}] [Gale.TuningAPI]
    (api : BallChordAPI) (tune : w.Tuned) (s : Sweep.Sensors x) :
    Hot (x.book t).surface :=
  Weather.hot api (weather hf x t (x.scanner tune s)) tune w.soft

end Audition
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
