module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Through
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor

/-!
# Change layers along unary motion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Filter

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

variable {x : Pod S B} {i : v.Ramp x} {c : Caller x L} {n : ℕ}
variable {Y : Fin n → v.Years → Tokens} {E : Battery v.machine}

lemma up (w : WharfLe x.wharf v.wharf) {p : v.Years → Prop}
    (h : ∀ᶠ t in v.U.f, ∀ᶠ j in x.edict.st.U.f, p (t,j)) : ∀ᶠ y in v.st.U.f, p y := by
  apply (UFrame.eventually_prod _).mpr
  rwa [w.uf]

lemma snd (w : WharfLe x.wharf v.wharf) :
    Tendsto Prod.snd v.st.U.f x.edict.st.U.f := by
  change Tendsto _ _ x.wharf.st.U.f
  rw [← w.uf]
  exact v.turret.snd _

abbrev layerBattery (E : Battery v.machine) (t : v.turret.T) : Battery B := fun j => E (t,j)

abbrev layerStep {Z} (f : StepOp Z E) (t) :
    StepOp (Z ∘ Prod.mk t) (layerBattery E t) := fun j => f (t,j)

lemma reset (i : v.Ramp x) (w : WharfLe x.wharf v.wharf)
    {b : Entry I x.P.Yaw} (s : Spare v.st.U (full Y))
    (h : ∀ᶠ t in v.U.f,
      Schedule.SetUp x.edict.st b (fun j => Y j ∘ Prod.mk t) (layerBattery E t)) :
    Schedule.SetUp v.st ((v.legacy i).entry b) Y E where
  nonneg := h.exists.choose_spec.nonneg
  approaches :=
    let d := h.exists.choose_spec.approaches
    let k := snd w
    ⟨d.supports.mono w.sub,(k.eventually d.current).mono fun _ g => g.mono w.sub,
      k.eventually d.le,d.tendsto.comp k⟩
  disj := up w (h.mono fun _ g => g.disj)
  pay j := up w (h.mono fun _ g => g.pay j)
  rank := up w (h.mono fun _ g => g.rank)
  usage := by
    have a : ∀ᶠ t in v.U.f, Allowed v.wheel.U v.wheel.K v.F (full Y ∘ Prod.mk t) :=
      h.mono fun _ g => w.allowed g.usage.toAllowed
    exact ⟨⟨(UFrame.eventually_prod _).mpr (a.mono fun _ g => g.valid),
      (UFrame.eventually_prod _).mpr (a.mono fun _ g => g.fits)⟩,
      up w (h.mono fun _ g => g.usage.regular),
      Eventually.of_forall fun _ _ _ => trivial,s⟩

variable [Bakery.Kit]

variable (lanes : v.m.HasLanes)
include lanes

lemma pay_across (g : v.m.IsRamp i.map) (w : WharfLe x.wharf v.wharf)
    {a : Month P k} (h : a.Valid) (e : Escort a i c)
    (u : Harbor v.st (P.office k) v.head)
    (b : Entry I x.P.Yaw)
    (s : Schedule.SetUp v.st ((v.legacy i).entry b) Y E)
    (f : ∀ j, StepOp (Y j) E)
    (hy : ∀ᶠ t in v.U.f, c.schedule.admits b (fun j => layerStep (f j) t)) :
    RunsFee v.st v.st.Open (P.office k).duo v.head b.width ((v.legacy i).yaw b.yaw)
      (fun j => Op.ofStep (f j)) := by
  have team : Bakery.Team v.wide b.width Y :=
    ⟨s.usage.toAllowed,Turret.buffered_out s.usage.spare.roleSpare,s.disj,
      fun j => up w (hy.mono fun _ d => d.2.2.1 j),
      fun j => s.approaches.congr ((s.pay j).mono fun _ d => d.symm)⟩
  let D (t) := c.schedule.admits b (fun j => layerStep (f j) t)
  have ex (t) (d : D t) :
      ∃ y : ∀ j, Button B (Y j ∘ Prod.mk t),
        Plays x.edict.st (fun j => layerStep (f j) t) y ∧ ∀ j, c.win b.width b.yaw (y j) :=
    d.2.2.2
  have ne (t) : Nonempty (∀ j, Button B (Y j ∘ Prod.mk t)) :=
    ⟨fun j k => ⟨_, f j (t,k)⟩⟩
  choose! y ey using ex
  let z : ∀ j, Button v.machine (Y j) := fun j r => y r.1 j r.2
  obtain ⟨_,amp,l,-⟩ := hy.exists
  exact u.runs f s (through lanes g h e l amp team f z (up w (hy.mono fun t d => (ey t d).1))
    (fun j => hy.mono fun t d => (ey t d).2 j))

lemma platform {d : Appointment P} (h : d.Valid n)
    (g : v.m.IsRamp i.map) (w : WharfLe x.wharf v.wharf)
    (e : ∀ k, Escort (d.month k) i c)
    (u : ∀ k, Harbor v.st (P.office k) v.head) :
    Platform P i c := by
  intro _ b Y E f s hy k
  refine pay_across lanes g w (h.month k) (e k) (u k) b
    (reset _ w ?_ (Eventually.of_forall fun _ => s)) (fun j => v.liftStep (f j))
    (Eventually.of_forall fun _ => hy)
  have r : Spare v.wheel.U (full Y) := by
    exact Eq.mpr (congrArg (fun V => Spare V (full Y)) w.uf) s.usage.spare
  have hash : full (fun j => Y j ∘ Prod.snd) = (full Y ∘ Prod.snd : v.Years → Tokens) := rfl
  rw [hash]
  exact ⟨Turret.buffered_up r.batchSpare,Turret.buffered_up r.roleSpare⟩

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
