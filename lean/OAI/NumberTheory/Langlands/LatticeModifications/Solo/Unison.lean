module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Consensus
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse.HarmonyOn.Chord
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Bias
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Good.Watch
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Dart

/-! # Harmony via the wage service -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo
open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

open Wall Wall.WT AG AG.Space
open scoped AG.Concrete LatticeModifications.Concrete

variable [VelocityKit.{0}] {W : Palace S}

omit [VelocityKit] in
lemma Pulp.gauge_includes (P : Pulp W) {g : Rise P.l Unit} (z : g.Tags)
    {G K : Face} (s : G ⊆ K) :
    (P.gauge z G).Includes (P.gauge z K) (G.extendTo K) where
  nonneg h := by rw [Face.rx_extendTo]; exact Face.extendTo_nonneg h
  lit {x} _ ne := by
    rw [Face.rx_extendTo]
    intro t
    apply ne
    have c : K.extendTo G (G.extendTo K x) = x := by
      rw [← LinearMap.comp_apply, Face.extendTo_comp _ s, Face.extendTo_self]
      rfl
    rw [← c, t, map_zero]
  equals x := by
    funext i
    rw [Face.rx_extendTo, gauge_width, gauge_width, panels_extendTo P s]

namespace Concourse

variable [Serre.Available.{0}] [W.Installed] [Payroll W]
  (x : Concourse W)
  {g : Rise x.P.l Unit} (z : g.Tags) (j : ℕ) {d : Diadem g} (k : Crown d) (c : Census)

variable {G K : Face} {x z j k c}

theorem program [Reamp.{0}] [Desk W]
    {D : Daylight S} {r : Reservoir}
    (prod : x.P.tape.Producer (W.fleet x.P.p) (c.emblem x.P.l))
    (pay : Payor W D r c) (bias : Bias W c)
    (E : x.P.Brief z x.ambient j k c) (v : x.Lit z x.ambient) :
    x.Program z j k c where
  dawn := E.viable.toFits.dawn E.viable.duty.warm (.of_forall fun _ => x.high)
  admits t A := ((bias.cut (A.thin.brief E) t).width x.mode x.high A.act).admits
  brief := E
  lit := v
  prod := prod
  accredited A := pay.accredited (A.thin.brief E) x.high A.act

variable (x z j k)

abbrev bounty (A : x.Spot G) :
    (d.A.alcove (x.P.gauge z G)).Bounty A.venue :=
  x.P.widthWage z G j k x.mode x.high A.d A.m

def Passage (A : x.Spot G) (B : x.Spot K) (f : A.venue.C ⟶ B.venue.C) : Prop :=
  (x.bounty z j k A).Delivers Eq (G.extendTo K) (x.bounty z j k B) f 1

variable {x z j k} {A : x.Spot G} {B : x.Spot K}

namespace Program

variable (p : x.Program z j k c)
include p

lemma weave [BoothAPI] (w : A.Weaves B) :
    x.Passage z j k A B (A.next B) := by
  have register := (BoothAPI.serve x.P.slot p.prod.toMailbox).year x.high
  have transfer := register.transfer (p.accredited A).admitted (p.accredited B).admitted
    (J := FieldSetup.Jog.still) ⟨rfl, fun _ _ _ => ⟨rfl,rfl⟩⟩ w.deck (p.aug w)
  have h := transfer.delivers x.mode (p.admits w.thin B)
  refine Ordnance.ChartBook.Bounty.Duet.enlarge h ?_
  rintro _ _ ⟨_,_,u,rfl,rfl⟩
  exact congrArg _ (eq_of_heq u.2)

lemma walk [BoothAPI] (t : x.P.Thin G x.ambient)
    {u v} (a : x.Fits G u) (b : x.Fits G v) (l : u.tempo ≤ v.tempo) :
    x.Passage z j k (x.stop t a) (x.stop t b) (x.walk G u v) := by
  have src := p.accredited (x.stop t a)
  have tgt := p.accredited (x.stop t b)
  have carries := (BoothAPI.serve x.P.slot p.prod.toMailbox).carries x.high
    src.brief.sub p.brief.viable.fits src.admitted.active a b l x.mode
  unfold Passage
  rw [Face.extendTo_self]
  exact carries.delivers (tgt.cinema p.prod x.mode).pays

variable [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]

variable [AG.Good (pt (x.P.l.roster Unit).k)]
  [MarkProper (x.P.l.roster Unit).p (x.P.l.roster Unit).k (x.P.l.roster Unit).n (x.P.l.roster Unit).E]
  [ReelBase (x.P.l.roster Unit)]

variable [(x.P.l.roster Unit).Valid]
  [ChowPointAPI (x.P.l.roster Unit).k] [ProperCancel (Space (x.P.l.roster Unit).k)]

variable (basis : Launch (x.P.l.roster Unit))
include basis

variable (i : (x.P.l.roster Unit).I) (n : ℕ) (e : ((g.shape g.base).profile i).Aux → ℕ)
    (C : Canvas d.A.D) (α : MarkCH C.rep ((g.shape g.base).profile i).word)

lemma echo (s : G ⊆ K) (v : x.Lit z G) (w : x.Lit z K) {f} (pass : x.Passage z j k A B f) :
    Echo (x.native z j k i n e C α A) (x.native z j k i n e C α B) f := by
  intro X Y iso
  have t := (basis.sound p.brief.ready).consensus v w (x.P.gauge_includes z s)
    ((p.accredited A).cinema p.prod x.mode) ((p.accredited B).cinema p.prod x.mode)
    pass i n e C α iso
  exact t

variable [BoothAPI]

lemma harmonyOn : HarmonyOn (x.Lit z) (x.native z j k i n e C α) where
  weave v w _ _ h := p.echo basis i n e C α h.thin.sub v w (p.weave h)
  walk v t _ _ a b l := p.echo basis i n e C α le_rfl v v (p.walk t a b l)

theorem consensus [Theme.GrowLaw] [BareLaw] [DayLaw] :
    x.Consensus z j k c :=
  ⟨p, fun i n e C α => (p.harmonyOn basis i n e C α).extend p.toOpen p.lit⟩

end Program
end Concourse
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
