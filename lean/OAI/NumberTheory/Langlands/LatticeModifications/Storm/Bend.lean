module
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Bolt
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Cloud

/-!
# Conducting through replay

Near and far funding in a new terrain (with special-purpose columns).
For a Duo, a bend for each. Reading transfers back to the actual
appointments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
open ArithmeticIntersections Arith LatticeModifications Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide Stereo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {D : Daylight S} {a : S.QuakeShape}

variable {c : Counter W}
  {X : WireSys W.bg.N}
  {r : Rider c a} {t : r.Place}

structure Bend (r : Rider c a) (X : WireSys W.bg.N) where
  copy : r.Place
  lag : r.Place
  path (I : Type) : Mission.Run (fun _ : I => X) r.out r.l (fun _ => a)

namespace Bend

variable (b : Bend r X)

structure Open (t : r.Place) : Prop where
  mirror : Mirror c.face b.copy t
  fits : b.copy.Fits c.face
  near (I : Type) (U : UFrame I) : Cloud (P := r.stay) b.copy (r.stay.office b.copy U).run b.copy
  far (I : Type) : Cloud (P := r.stay) b.copy (b.path I) b.lag

variable [VelocityKit.{0}]

abbrev trail (I : Type) : Meeting S (fun _ : I => X) :=
  ⟨r.out,r.l,a,b.path I,(r.tune.dial c.j).b⟩

def Paid [Serre.Available.{0}] (D : Daylight S) {I : Type} {U : UFrame I}
    (K : Career W.shop U (fun _ => c.seat.sys))
    (E : U.Epoch) (wide : PIT.Qty → Prop) : Prop :=
  ∃ μ, K.Funded (r.meet b.copy U) D E r.n wide μ ∧
    K.Funded (b.trail I) D E r.n wide μ

end Bend

variable [VelocityKit.{0}] [Serre.Available.{0}] [Reamp.{0}]
variable {b : Bend r X}

variable {I : Type} {U : UFrame I}
  {d : Deck U} {m : (c.seat.script.theme I).Records}

lemma scene_runs [U.CI] (g : Delight W D) (s : r.Scene t D) (k : r.rank t d m) :
    (c.series d m).Runs :=
  ((s.patron k).ready g.shoulder (g.backs s.vi k).seated).2

lemma Bend.Open.paid (h : b.Open t) (g : Delight W D)
    (s : r.Scene t D) (k : r.rank t d m) :
    b.Paid D (c.series d m) d.epoch c.high.Wide :=
  ⟨_, (h.near I U).funds g s h.mirror.colors h.fits k,
    (h.far I).funds g s h.mirror.colors h.fits k⟩

lemma Bend.Open.echo [U.CI] (h : b.Open t) (pr : Prism W.shop) (g : Delight W D)
    (s : r.Scene t D) (k : r.rank t d m) :
    Echo (c.series d m) (r.meet b.copy U) (r.meet t U) c.high.Wide := by
  obtain ⟨_,fund,-⟩ := h.paid g s k
  have run := scene_runs g s k
  have a := funded_audit (M := r.meet b.copy U) run fund (r.stay.office_opens b.copy _).works
  have fee : (c.series d m).Funded (r.meet t U) D d.epoch r.n c.high.Wide
      ((r.stay.office t U).bill r.tune c.j) := g.funds s k
  have b' := funded_audit (M := r.meet t U) run fee (r.stay.office_opens t _).works
  have e : Stereo.Encore c.face U (r.meet b.copy U).run (r.meet t U).run :=
    .of_forall fun _ => ⟨.id _,.of_forall fun _ => h.mirror,fun _ _ _ e => e⟩
  exact pr.replay (M := r.meet b.copy U) (r := (r.meet t U).run) a b'
    (e.mono s.sky.sub)

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
