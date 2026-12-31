module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.RefrainAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Optic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingOffice
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Rewind
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LoginProof

/-!
# Repeated paid measurements
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Supply PIT Emission Wall _root_.Filter

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
open scoped Ac

namespace PIT

variable {I J : Type} {M : Machine I} {U : UFrame I} {V : UFrame J}

abbrev Sheet.reprise {N : I → Ac.{0}} {D : Type} (v : Sheet N D) (r : J → I) :
    Sheet (fun j => N (r j)) D where
  tag := v.tag.retake r
  box := v.box.retake r

def Receipts.reprise {a : Batch M.N} (f : Receipts M a) (r : J → I) :
    Receipts (M.retake r) (a.retake r) :=
  fun j t => ⟨(f (r j) t).root, (f (r j) t).rest, (f (r j) t).fee⟩

theorem Receipts.Valid.reprise {a} {f : Receipts M a} (h : f.Valid U) (r : V.Reindex U) :
    (f.reprise r).Valid V :=
  (r.tendsto.eventually h).mono fun _ h t =>
    ⟨(h t).principal, (h t).rest, (h t).mint⟩

theorem Plate.claim_reprise {p : Lamps M} (P : Plate p) {a} (f : Receipts M a) (r : J → I) (j) :
    (P.reprise r).claim (f.reprise r) j = P.claim f (r j) := rfl

end PIT

namespace PIT

variable {I J D T ι : Type} [AddCommGroup D] [SmallCategory T] {M : Machine I}

private abbrev park (B : Playbill M D ι) (H : Hedge M) (h : Heading D ι) :
    Playbill M D ι :=
  { B with edict := { B.edict with head := h }, grove := H.grove }

variable {r : J → I} {H : Hedge M} {K : Hedge (M.retake r)}
    (B : Playbill M D ι) (C : Playbill (M.retake r) D ι)
    (h : Heading D ι) (e : H.Reprise r K)
    (A : AF B.reader.heart.C C.reader.heart.C) (q : Abacus M D T)

local notation "B'" => park B H h
local notation "C'" => park C K h

private lemma encore (sc : A.Scales 1)
    {pass : ∀ v v' : Sheet M.N D, MX M v.box v'.box → Prop}
    (ok : q.Alert B' pass)
    (P : Sheet M.N D → Prop)
    (lit : ∀ {x z}, (q.roll B').live x z → P (q.plate B' x z))
    (i : ∀ v : Sheet M.N D, P v → (C.reader.obj (v.reprise r) ≅ A (B.reader.obj v)))
    (square : ∀ v v' a b f, pass v v' f →
      C.reader.map (v.reprise r) (v'.reprise r) (MX.retake f r) ≫ₐ (i v' b).hom =
        (i v a).hom ≫ₐ A.map (B.reader.map v v' f)) :
    Roll.Faired B.reader.heart C.reader.heart (q.roll B')
      (((q.retake r).roll C').pre (e.seeds h.eff)) 1 1 1 := by
  refine (congrArg (Roll.Faired _ _ _ _ _ _) (show (1:ℝ)*1/1 = 1 by norm_num)).mp ?_
  refine Roll.Faired.along sc one_pos ?_
  refine
    { live := id
      iso _ _ u := i _ (lit u)
      test x _ _ f u w := square _ _ (lit u) (lit w) _ (ok.nav x f u w)
      edge f t u w := ?_ }
  have g := square _ _ (lit u) (lit w) _ (ok.stroke f t u w)
  cases f <;> exact g

end PIT

namespace Teller

variable [Serre.Available.{0}]
variable {I J : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {V : UFrame J} {F : Face}
    {r : V.Reindex U} {m : T.Records} {p : x.Wide}
    {R : Roster} {S : Wall.Shape R} {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit ((copybook m r).station V F)
      ((x.pull r).wide (fun i => p (r i)) (copybook m r)) P}
    {b : x.Buttons} {g : (x.pull r).Buttons} {n : ℕ → ℕ}

abbrev echoAir (r : V.Reindex U)
    (D : Deposit (m.station U F) (x.wide p m) P)
    (E : Deposit ((copybook m r).station V F)
      ((x.pull r).wide (fun i => p (r i)) (copybook m r)) P) :
    AnnualRelay U D.office.ink V E.office.ink 1 where
  index := r
  year _ := .id _
  exact _ := .id _
  short := Eventually.of_forall fun _ _ => id
  nonneg := zero_le_one
  scale _ _ h := by rw [one_mul]; exact h.comp r.tendsto

variable [DepositLaw]
    (l : D.Fits b n) (k : E.Fits g n) (h : D.Refrain r E)
    (v : Sheet (x.machine m).N P.Yaw)

local notation "src" => Valuable (M := x.machine m) (m.station U F) P.ledger.heading
local notation "dst" => Valuable (M := Machine.retake (x.machine m) r)
    (Theme.Records.station (copybook m r) V F) P.ledger.heading

include l k h

lemma repriseRoom (a : src v) (c : dst (v.reprise r)) (i : Bool) :
    (echoAir r D E).relay.af.sub (D.office.airRoom (m.station U F) v i) =
      E.office.airRoom ((copybook m r).station V F) (v.reprise r) i := by
  have f := ((l.served.dawn.reg.rules a).auth).reprise r
  have g := k.served.dawn.reg.reckons c.swarm f
  rw [← (k.served.dawn.reg.rules c).airClaim_eq i f]
  have u := h.plate a.live i
  refine Eq.trans ?_ (le_antisymm (g.airClaim_le u.1) (g.airClaim_le u.2))
  refine ((echoAir r D E).cut (D.office.room v i)).trans ?_
  apply congrArg (haze V E.office.ink).fuse.cut
  funext j
  exact (AF.id_sub _)

variable {v}

local notation "toAir" => AnnualRelay.relay (echoAir r D E)

lemma reprisePorts (a : src v) (c : dst (v.reprise r)) :
    (echoAir r D E).relay.PortsMatch (D.office.ports v) (E.office.ports (v.reprise r)) (aid _) := by
  constructor
  · exact (IsoA.refl _).hom_epic
  · erw [Mor.aid_pull]
    exact repriseRoom l k h v a c false
  · erw [Mor.aid_pull]
    exact repriseRoom l k h v a c true

local notation "stepAir" => Relay.step toAir (amberPath D.office.ink) (amberPath E.office.ink)

def repriseIso (a : src v) (c : dst (v.reprise r)) :
    E.paint.bill.reader.obj (v.reprise r) ≅ stepAir (D.paint.bill.reader.obj v) :=
  Welcome.toIso ((reprisePorts l k h a c).iso (l.served.dawn.reg.rules a).good)

lemma repriseNatural {v'} (a : src v) (c : dst (v.reprise r))
    (a' : src v') (c' : dst (v'.reprise r))
    {f} (t : (D.office.lease (m.station U F)).pass false v v' f) :
    E.paint.bill.reader.map _ _ (f.retake r) ≫ₐ (repriseIso l k h a' c').hom =
      (repriseIso l k h a c).hom ≫ₐ (stepAir).map (D.paint.bill.reader.map _ _ f) := by
  have rb := l.served.dawn.reg.rules a
  have ra := l.served.dawn.reg.rules a'
  have z := (rb.pass_false_iff ra _).mp t
  refine ((reprisePorts l k h a c).flash_natural (reprisePorts l k h a' c')
    rb.good ra.good (D.office.map f) (E.office.map (f.retake r)) ?_ (z false) (z true)).symm
  erw [Mor.aid_seq, Mor.seq_aid, AnnualRelay.map]
  rfl

variable [SwitchgearAPI]
    {Z : Type} [SmallCategory Z] (q : Abacus (x.machine m) P.Yaw Z)

local notation "repriseMap" => Hedge.Reprise.seeds (reprise x m r F) P.ledger.heading.eff

theorem repriseFaired
    (i : q.Loaded D.paint.bill (.id _)) (j : (q.retake r).Loaded E.paint.bill repriseMap) :
    Roll.Faired D.paint.bill.reader.heart E.paint.bill.reader.heart
      (q.roll D.paint.bill) (((q.retake r).roll E.paint.bill).pre repriseMap) 1 1 1 := by
  have a : ∀ {v z}, (q.roll D.paint.bill).live v z → src (q.plate D.paint.bill v z) :=
    fun u => (i.lit u).valuable l.aboard.pad l.served.polished.basic.heading
  have c : ∀ {v z}, (q.roll D.paint.bill).live v z → dst ((q.plate D.paint.bill v z).reprise r) :=
    fun {v z} u => (j.lit (x := v) (t := z) u).valuable k.aboard.pad k.served.polished.basic.heading
  have ok := l.served.sent.awake l.served.exterior l.served.polished.toProduction q i
  exact encore D.paint.bill E.paint.bill P.ledger.heading (reprise x m r F)
    stepAir q ((echoAir r D E).relay.step_scales _ _ (echoAir r D E).scales)
    ok (fun v => src v ∧ dst (v.reprise r))
    (fun u => ⟨a u,c u⟩) (fun _ v => repriseIso l k h v.1 v.2)
    (fun _ _ v v' _ => repriseNatural l k h v.1 v.2 v'.1 v'.2)

end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
