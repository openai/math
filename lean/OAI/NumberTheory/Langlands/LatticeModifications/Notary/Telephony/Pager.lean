module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Airwaves

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim.Fife

/-! Yellow law from background facts and antenna traffic. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary

open Point Terrain Supply _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {S : FieldSetup F} {B : Backdrop}
  (good : ∀ o : Outpost B, S.Scope o.p → Prop)

/-- All background obligations for the sensors. -/
def Telephony : Prop :=
  ∃ ok : ∀ {I} (o : Beacon B I), S.Scope o.p → Prop,
    Airwaves ok ∧ ∀ ⦃o l I⦄, good o l → ok (Beacon.const I o) l

namespace Telephony

variable {I : Type} {T : I → WireSys B.N} {p q : Claim S T}
  {D : Daylight S} {U : UFrame I} {z : I → Badge → ℕ} {A : Badges}
  {b : Col} {f : Face} {t : Tuner}
  {φ : ∀ i, Broadcast S B (T i) f t}
  {good}

lemma spark (g : p.Fife D U z A b φ) (k : q.Fife D U z A b φ)
    (sh : p.Shares U A b q)
    {E : Dress} (w : E.Sewn U z A) (e : E.f = insert b A.face)
    (x : g.play.s.Festival g.play.o E) :
    Rack.Spark z A E.hull U p q where
  sub := w.sub.trans E.keep_sub
  slots := g.slots_eq e
  flight := w.sky.rocket.flight
  fast := ⟨_,w.anchor,w.sky.rocket.fast⟩
  first := g.gloss w e
  second := k.gloss w e
  usual := x.usual
  paid := x.paid
  full := x.full
  common := sh _ _ (by rw [g.vib.slot, g.slots_eq e,g.dawn.slots]) w.sky.rocket.mild
    ⟨(E.hull_face.trans e).le,w.sky.rocket.flight⟩

lemma ring (phones : Telephony good)
    (gp : good p.o p.l) (gq : good q.o q.l)
    (h : QuasiDouble D U z A b f φ p q)
    (pp : p.Pale) (qp : q.Pale) (normal : Normalized U z A)
    (η : ℝ) (he : 0 < η) :
    ∃ W, Claim.Pilot U z A p q η W ∧ W.face = insert b A.face := by
  have g : p.Fife D U z A b φ := ⟨h.fst,h.first,pp⟩
  have k : q.Fife D U z A b φ := ⟨h.snd,h.second,qp⟩
  obtain ⟨m,xs,ys⟩ := (g.screen.and k.screen).exists
  obtain ⟨a,ha,en⟩ := normal
  have r : Rocket U z a A := ⟨ha,en,g.dawn.mild,h.fst.year⟩
  have matchP : g.play.Matched k.play := ⟨h.span,h.mask,h.yaw,rfl⟩
  obtain ⟨ok,phones,on⟩ := phones
  have gp : ok g.play.o g.play.l := on gp
  have gq : ok k.play.o k.play.l := on gq
  have v := phones.traffic (a := g.play) (a' := k.play) gp gq matchP m η he
  have x := (phones.sub gp g.play.s).festival
    (g.play.s.usual_regular (p.run.zoom z) (phones.income gp)) (phones.ranks gp)
  have y := (phones.sub gq k.play.s).festival
    (k.play.s.usual_regular (q.run.zoom z) (phones.income gq)) (phones.ranks gq)
  obtain ⟨_,⟨n,hn,v⟩,x,y,d⟩ :=
    (v.and_eventually (x.and (y.and (Dress.ready r (Finset.subset_insert b _))))).exists
  obtain ⟨E,w,e,ew,hn⟩ := d n hn
  obtain ⟨G,j,v⟩ := v E ew hn (g.wears w e) (k.wears w e)
  replace x := x E ew (g.wears w e)
  replace y := y E ew (k.wears w e)
  let : (p.run.during U).CI := g.play.s.ci
  exact ⟨_, Rack.launch (spark g k h.shares w e x)
    (g.service w e x xs j.fits j.thin j.left)
    (k.service w e y ys j.fits j.thin j.right)
    (g.surplus w e x v), E.hull_face.trans e⟩

theorem yellowLaw (phones : Telephony good) (D : Daylight S) : YellowLaw D good := by
  intro _ _ _ _ _ _ _ _ _ p q gp gq h normal η he
  obtain ⟨_,k,e⟩ := phones.ring (p := p.pale) (q := q.pale) gp gq
    (Claim.quasi_pale h) h.fst.pale_ok h.snd.pale_ok normal η he
  exact ⟨_,Claim.unpale h k e⟩

end Telephony
end OAI.NumberTheory.Langlands.LatticeModifications.Notary
