module

public import OAI.NumberTheory.Langlands.LatticeModifications.Refrain
public import OAI.NumberTheory.Langlands.LatticeModifications.Saddle

/-!
# Synchronizing an abacus through a repetition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Supply PIT Emission Wall _root_.Filter

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
open Lab

namespace Teller

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R} {x : Years K T} {U : UFrame I} {F : Face}
    {m : T.Records} {p : x.Wide} {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {b : x.Buttons} {n : ℕ → ℕ}

/-- Turn a wheel for the spokes into a licensed abacus. -/
def opticWheel {x : Years K T} {m : T.Records}
    {z : P.footing.Ray → Forge (x.machine m)} (w : Forge.Wheel z) :=
  Abacus.mk (x.scenery.stamp m F) (w.ruler (spokes I P))

lemma opticWheel_valid [Serre.Available.{0}] [Forge.DialLaw] (l : D.Fits b n)
    {z : P.footing.Ray → Forge (x.machine m)} {w : Forge.Wheel z}
    (ok : w.Ok D.layer (spokes I P)) :
    (opticWheel w).Valid D.paint.bill P.footing.stencil 1 (.id _) := by
  obtain ⟨_,a⟩ := l.age
  have c := Forge.DialLaw.calibrated ok l.base
  rw [← at_spokes (I := I)]
  refine ⟨⟨one_pos, a.atMark.scaled,
    fun i => a.atMark.fits a (c.accepts i).usage, fun v => ?_⟩, c⟩
  change (x.scenery.stamp m F).Fits _ (Batch.word v.1.val.w v.1.val.aux)
  apply a.atMark.fits a
  rw [Batch.use_word]
  exact v.1.property.usage

end Teller

namespace Teller

variable {I J : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {V : UFrame J} {F : Face}
    {r : V.Reindex U} {m : T.Records} {p : x.Wide}
    {R : Roster} {S : Wall.Shape R} {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit ((copybook m r).station V F)
      ((x.pull r).wide (fun i => p (r i)) (copybook m r)) P}
    {b : x.Buttons} {g : (x.pull r).Buttons} {n : ℕ → ℕ}

abbrev Scripts (x : Years K T) (m : T.Records) (P : Counter S F) :=
  P.footing.Ray → Reel (x.machine m) P.Yaw

variable {d : ℕ} {f : Scripts x m P}

abbrev pits (f : Scripts x m P) (d : ℕ) (v : P.footing.Ray) :=
  (f v).forge d (P.ledger.width v.1) (P.ledger.yaw v.1)

abbrev refracts (f : Scripts x m P) (r : J → I) : Scripts (x.pull r) (copybook m r) P :=
  fun v => (f v).reprise r

abbrev refract (w : Forge.Wheel (pits f d)) (r : J → I) :
    Forge.Wheel (pits (refracts f r) d) :=
  fun v i => w v (r i)

lemma refract_optic (w : Forge.Wheel (pits f d)) (r : J → I) :
    opticWheel (refract w r) = (opticWheel w).retake r := by
  let := Fintype.ofFinite P.footing.Ray
  unfold opticWheel Abacus.retake
  congr 1
  change Ruler.mk _ _ = Ruler.mk _ _
  congr 1
  funext a
  let t : Entry I P.Yaw →+ Entry J P.Yaw :=
    { toFun := fun e => e.retake r
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change 0 + ∑ v, spokes J P v (a.level v) =
    t (0 + ∑ v, spokes I P v (a.level v))
  rw [map_add,map_zero,map_sum]
  rfl

lemma readyRefract (w : Forge.Wheel (pits f d)) (v)
    (z : (pits f d v).Ready D.layer.st D.layer.guard D.layer.roles (w v)) :
    (pits (refracts f r) d v).Ready E.layer.st E.layer.guard E.layer.roles
      (refract w r v) := by
  refine ⟨?_, z.grows.comp r.tendsto,(r.tendsto.eventually z.loaded).mono ?_⟩
  · exact {
      valid := r.tendsto.eventually z.usage.valid
      fits := r.tendsto.eventually z.usage.fits
      regular := r.tendsto.eventually z.usage.regular
      roles := r.tendsto.eventually z.usage.roles
      spare := ⟨z.usage.spare.batchSpare.elim fun _ h => ⟨_, h.1,r.tendsto.eventually h.2⟩,
        z.usage.spare.roleSpare.elim fun _ h => ⟨_, h.1,r.tendsto.eventually h.2⟩⟩
    }
  · exact fun _ a => ⟨a.chip,a.disj,a.spark,a.anchor,a.anchor_disj,a.balance,a.aux⟩


theorem prism (l : D.Fits b n) (k : E.Fits g n) (h : D.Refrain r E) :
    ∃ (f : Scripts x m P) (w : Forge.Wheel (pits f (F.light n))),
      w.Ok D.layer (spokes I P) ∧
      (refract w r).Ok E.layer (spokes J P) := by
  have : (m.station U F).U.CI := l.ci
  let vv := fun v : P.footing.Ray => l.healthy.open_footing _ v.property
  choose f hf using fun v => h.reel (vv v)
  let p := pits (P := P) f (F.light n)
  have src : Forge.Factory p D.layer (spokes I P) := by
    refine ⟨fun v => (hf v).2.2.stocks _, fun v => ?_⟩
    exact (l.toPosted.bright (w := x.wharf m U F) (vv v) (hf v).1 l.dim.le).backs l.age.choose_spec.decks.growing
  obtain ⟨w,o⟩ := src.wheel l.base
  refine ⟨_,w,o, fun v => ?_, fun _ _ e => r.tendsto.eventually (o.disj e)⟩
  have z := readyRefract (E := E) (D := D) w v (o.deploy v).toReady
  have y := k.toPosted.bright (w := (x.pull r).wharf (copybook m r) V F) (vv v) (hf v).2.1 k.dim.le
  exact ⟨z,y.axis,y.license _ {z.usage with roles := .of_forall fun _ _ _ => trivial} _ z.grows⟩

end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
