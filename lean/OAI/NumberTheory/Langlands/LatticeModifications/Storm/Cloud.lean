module
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Haze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight.Serve

/-!
# Far funding at a haze. Issued off the near seat, so not even
wire qualification of the farther visit is needed for this step.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
open ArithmeticIntersections Arith LatticeModifications Supply Emission ArithmeticShtukas Gig Choreo Stereo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {D : Daylight S} {a : S.QuakeShape}
variable {I : Type} {P : Solo.Stay W} {t : Terrain P.l fun _ => a}

variable {U : UFrame I} {lag : Terrain P.l fun _ => a}
  {X : I → WireSys W.bg.N}

abbrev Cloud (t : Terrain P.l fun _ => a)
    (r : Mission.Run X P.out P.l (fun _ => a)) (lag : Terrain P.l fun _ => a) :=
  ∀ U, Haze t (r.during U) r.site lag

variable {r : Mission.Run X P.out P.l (fun _ => a)}
  [VelocityKit.{0}]
  {θ : Tune P.l a} {j : ℚ}

variable {t' : Terrain P.l fun _ => a}

lemma Cloud.breeze (h : Cloud t' r lag) (s : P.Scene t θ j D)
    (c : ∀ x ∈ P.face, t'.colors x = t.colors x) (f : t'.Fits P.face) (d : Deck U) :
    Breeze D θ d P.face (fun _ => P.sched) (pitch U r) r.site lag P.vol where
  sky := (h U).shadow s c
  pos := (P.pulp t).vol_pos
  cordial := {
    season := (h U).season
    after := fun _ _ => .of_forall fun _ => (h _).season
    quotients := by
      rw [(h U).sched]
      exact ((reflected_fit s.vi.toFits c f).brief _).quotients }

variable [Reamp.{0}] [Serre.Available.{0}]
  {d : Deck U} {m : (P.seat.script.theme I).Records}

lemma Cloud.funds (h : Cloud t' r lag) (g : Delight W D)
    (s : P.Scene t θ j D)
    (c : ∀ x ∈ P.face, t'.colors x = t.colors x) (f : t'.Fits P.face)
    (k : (P.pulp t).RankDeck θ.pair.face d m) :
    ((P.role d m).series θ.pair).Funded
      ⟨P.out,P.l,a,r,(θ.dial j).b⟩
      D d.epoch θ.n (θ.high j).Wide ((θ.dial j).price t') := by
  rw [← (h U).price]
  have b := (g.backs s.vi k).seated
  exact (g.agency.fund P.strong ((h.breeze s c f d).checkout s.pos)
    b.under k.covers b.fueled b.ok rfl).mono fun _ e =>
      ((Tune.high_wide_iff s.sky.pair ..).mp e).2

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
