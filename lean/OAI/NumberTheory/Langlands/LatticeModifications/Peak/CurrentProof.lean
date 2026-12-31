module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.SourceSpring
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.CurrentTest

/-!
# Current price from fixed spring price

P4 `peak:tester`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

private lemma level {b : v.FareTag} (h : v.head.lab b = 0) (e : b.width = 0)
    (q : a.Insured) (u : v.Pick) :
    (P.office u).duo.Raises b.width b.yaw ∧
    (P.office u).duo.Close v.st v.head b.width b.yaw := by
  have eq (x d) : v.head.label (x+b.width) (d+b.yaw) = v.head.label x d :=
    (v.m.label_add ..).trans (by rw [show v.head.label b.width b.yaw = 0 from h, add_zero])
  constructor
  · intro x d z
    change v.m.zone _ _
    rw [Mount.zone,eq,e,add_zero]
    exact z
  · intro x d r s
    refine ⟨_,_,?_,q.quote u r,q.quote u s⟩
    unfold Month.premium
    rw [eq]

private theorem flow [SpringLaw] (d : v.Dew)
    (g : a.Ground n) (iss : a.Issued) (veh : a.Vehicle) :
    P.Flows d := by
  intro m δ q t t' e
  let b := fun k => d.shift t k + t'
  have h : ∀ᶠ k in atTop, P.Spring m (b k) (δ k) :=
    q.mono fun k => SpringLaw.spring g iss veh (b k) m (δ k)
      (d.marked e k) (d.warm e k) (d.up e k)
  have fail : ∀ᶠ k in v.turret.slow, ∀ c x (a : v.Yaw),
      v.F.White x → v.clear x (v.horizon a) →
      (P.failTest m b δ c x a.2).Cheap v.wheel.U k a.1.drift :=
    eventually_countable_forall.mpr fun c =>
      v.cheap g.mount false _ (h.mono fun _ hk => Envelope.cheapFail hk c)
  have slack : ∀ᶠ k in v.turret.slow, ∀ x (a : v.Yaw),
      v.F.White x → v.bright x (v.horizon a) →
      (P.slackTest m b δ x a.2).Cheap v.wheel.U k a.1.drift :=
    v.cheap g.mount true (P.slackTest m b δ) (h.mono fun _ hk => Envelope.cheapSlack g.mount hk)
  have free := v.turret.outer
    (P:=fun k i => ∀ z : v.Pool, z.test m (b k) i → z.free P (b k) i)
    (h.mono fun _ hk => hk.outer)
  filter_upwards [free,fail,slack] with k free fail slack l
  constructor
  · intro Y u p
    let z : v.Pool := ⟨u,Y⟩
    exact (UFrame.eventually_prod v.U).mpr
      ((free.and (z.reads.mpr p)).mono fun _ h => h.1 z h.2)
  · intro Y u y p r
    obtain ⟨r₁,r₂⟩ := level (d.annul e l) (d.collapse e l) veh.toInsured u
    refine ⟨r₁,r₂,?_,?_⟩
    · intro x a j c A m' o _ f
      let z : v.Stream := ⟨⟨u,Y⟩,y,A,m'⟩
      exact fail c x a o.white ((v.horizon_clear ..).mpr j) z (z.write p r o f)
    · intro x a j _ A m' o _ f
      let z : v.Stream := ⟨⟨u,Y⟩,y,A,m'⟩
      exact slack x a o.white ((v.horizon_bright ..).mpr j) z (z.write p r o f)

end Arena

theorem current [SpringLaw] : CurrentLaw where
  flows := Arena.flow

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
