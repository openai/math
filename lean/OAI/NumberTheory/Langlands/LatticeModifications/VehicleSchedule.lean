module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleSelection

/-!
# Vehicle motion: schedule layer case

Use the full strength of year payments: authorize scheduled events across
the outer year even with changing battery, words and chosen steps.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply

variable {I D ι : Type} [AddCommGroup D] {B : Machine I}

lemma Harbor.endorse_steps {s : Station I} {o : Office B D} {h : Heading D ι}
    (u : Harbor s o h) {n} {fee} {m q : Motion B n} {Y}
    (same : ∀ᶠ i in s.U.f, m i = q i)
    (setup : Schedule.SetUp s fee Y (ped q))
    (gain : ∀ᶠ i in s.U.f, ∀ a, (q i).gain a = deg (fill Y a i))
    (f : ∀ j, StepOp (Y j) (ped q))
    (perf : Performs s q f)
    (pay : RunsFee s s.Open o.duo h fee.width fee.yaw (fun j => Op.ofStep (f j))) :
    o.endorsed s s.Open h fee m := by
  let p : Schedule B D := {
    admits {_} b {_ _} g :=
      RunsFee s s.Open o.duo h b.width b.yaw (fun j => Op.ofStep (g j)) }
  have lic : p.Licensed s h o := by intros _ _ _ _ _ _ ok; exact ok
  have radius : Radii s q fee Y := { setup with gain := gain }
  have sch : p.Scheduled s fee q := ⟨Y,radius,setup,f,perf,pay⟩
  exact (u.schedule p lic).motion fee m ⟨q,sch,same⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
open PIT Supply Pillar Wall Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {a : Appointment P}
variable {x : Pod S B} {i : v.Ramp x} {c : Caller x L}

private structure PlanStep (B : Machine I) (n : ℕ) where
  q : Motion B n
  Y : Fin n → I → Tokens
  f : ∀ j, StepOp (Y j) (ped q)

variable {n : ℕ} {φ : Entry I x.P.Yaw} {m : Motion v.machine n}

lemma Passenger.schedule [Bakery.Kit] (h : Passenger a i c)
    (room : Footroom m)
    (e : ∀ᶠ t in v.U.f, ∃ q, LayerLift i t m q ∧ (c.schedule.orders x.edict.st).motion φ q) :
    P.bids.motion ((v.legacy i).entry φ) m := by
  have plan : ∀ᶠ t in v.U.f, ∃ d : PlanStep B n, LayerLift i t m d.q ∧
      Radii x.edict.st d.q φ d.Y ∧ Schedule.SetUp x.edict.st φ d.Y (ped d.q) ∧
      Performs x.edict.st d.q d.f ∧ c.schedule.admits φ d.f :=
    e.mono fun _ ⟨_,lift,q,⟨Y,r,s,f,p⟩,eq⟩ => ⟨⟨q,Y,f⟩,lift.congr eq,r,s,p⟩
  obtain ⟨d,good⟩ := pickSome plan
  let q := (v.legacy i).outerMotion (fun t => (d t).q)
  let Y : Fin n → v.Years → Tokens := fun j y => (d y.1).Y j y.2
  let f : ∀ j, StepOp (Y j) (ped q) := fun j y => (d y.1).f j y.2

  have same : ∀ᶠ y in v.st.U.f, m y = q y :=
    up h.wharf (good.mono fun _ g => g.1)
  have gain : ∀ᶠ y in v.st.U.f, ∀ a, (q y).gain a = deg (fill Y a y) :=
    up h.wharf (good.mono fun _ g => g.2.1.gain)
  have s := room (full Y) ((same.and gain).mono fun y ⟨e1,e2⟩ => by
    rw [e1,e2]
    simp [fill, full])
  have setup : Schedule.SetUp v.st ((v.legacy i).entry φ) Y (ped q) :=
    reset i h.wharf s (good.mono fun _ g => g.2.2.1)
  have perf : Performs v.st q f := by
    refine up h.wharf (good.mono fun t g => g.2.2.2.1.mono fun j gj a b ed => ?_)
    obtain ⟨eq,ea⟩ := gj a b ed
    exact ⟨eq, fun _ => ea (v.mask j)⟩
  exact fun k => (h.harbor k).endorse_steps same setup gain f perf
    (pay_across h.lanes h.ramp h.wharf (h.month k) (h.escort k) (h.harbor k)
      φ setup f (good.mono fun _ g => g.2.2.2.2))

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
