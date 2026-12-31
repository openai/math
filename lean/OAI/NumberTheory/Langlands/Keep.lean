module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BareFluent

/-!
# Legacy estate credentials

Require all basic historic laws at D (generous awards) and EP.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}


variable [AddCommGroup D]

namespace Arena

structure Estate (a : Arena x t s U f D ι) : Prop extends a.Ground, a.Ages where
  key : Keystone a.old a.office
  grant {k p shot} : a.office.Pays a.old.st a.old.st.Open k p shot → a.old.fired k p shot
  ep (c : a.Trail) : Keystone c.edict c.office

namespace Estate
variable {a : Arena x t s U f D ι}
variable (h : a.Estate)
include h

lemma basic (β : a.Ballot) : (a.edict β).Basic :=
  a.vase.basic _ _ _ β h.key.basic

lemma fired {k p shot} (β : a.Ballot)
    (w : a.office.Pays a.old.st a.old.st.Open k p shot) :
    (a.edict β).fired k p shot :=
  h.grant w


lemma approves (β : a.Ballot) :
    a.office.Approves a.old.st a.old.st.Open a.old.head (a.edict β).toOrders where
  motion x q p := h.key.appro.motion x q p.1
  fired := h.key.appro.fired
  apart := h.key.appro.apart

variable [OpenWater]

lemma ward : Ward a.old.st a.office.duo a.old.head (fleet.provider a.old.st a.engine) :=
  h.key.aboard.sail.ward _ _ h.key.basic.heading h.key.regular.toRates h.key.regular.stretch

lemma wardEP (c : a.Trail) : Ward c.edict.st c.office.duo c.edict.head
    (fleet.provider c.edict.st c.engine) :=
  let k := h.ep c
  k.aboard.sail.ward _ _ k.basic.heading k.regular.toRates k.regular.stretch

variable [HarborCore]

lemma harbor : Harbor a.old.st a.office a.old.head :=
  HarborCore.harbor h.ward h.key.basic.heading

lemma writesOld : HarborWrites a.old a.office :=
  HarborCore.write h.ward h.key.basic h.key.appro

lemma writes (β : a.Ballot) : HarborWrites (a.edict β) a.office :=
  HarborCore.write (e := a.edict β) h.ward (h.basic β) (h.approves β)

lemma writesEP (c : a.Trail) : HarborWrites c.edict c.office :=
  let k := h.ep c
  HarborCore.write (k.aboard.sail.ward _ _ k.basic.heading k.regular.toRates k.regular.stretch)
    k.basic k.appro

lemma roof (β : a.Ballot)
    (stops : ∀ z, Lit a.old.st a.old.head z → ∃ n, a.office.Stops a.old.st z n) :
    a.office.Roof (a.edict β) a.sleeve where
  valid := (h.writes β).laws.valid
  good := a.rd.good ..
  tight hz := ⟨h.writesOld.laws.rules (Lit.valuable rfl h.key.basic.heading hz), stops _ hz⟩
  guard _ g := g.mono fun i ok _ _ _ => t.ink_res _ _ _ (h.paper i) _ (ok _ _ _)

end Estate
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply
open scoped Ac

variable {B : Bench} {p : Lamp B}
variable {I D ι : Type} {M : Machine I}

def Film.forceSc (p : Film) (n : ℕ) : Scalar p.C where
  app X := p.force X n
  natural _ := p.force_natural _ _

lemma Lamp.Compatible.forceSc (h : p.Compatible p.τ) (n) :
    p.Compatible (p.film.forceSc n) := by
  intro X E
  change p.film.force (p.eval (X ⊗ₒ E)) n = p.eye.active.wr (p.film.force (p.eval X) n) E
  induction n with
  | zero => rw [Film.force,Film.force]; exact (p.eye.active.wr_aid ..).symm
  | succ n ih =>
    rw [Film.force,Film.force,ih,p.eye.active.wr_seq]
    exact congrArg (· ≫ₐ _) (h _ _)

namespace Office

/-- Literal penetration by the power-depth foot, for ordinary cut plates. -/
def Sole (o : Office M D) : Prop :=
  ∀ a, ∃ n, ∀ b i A, (o.ink i).foot _ n ≤ (o.duo.cut a b).cut i A

variable {o : Office M D}

abbrev force (o : Office M D) (n : ℕ) : Scalars o.lamp :=
  fun i => (o.ink i).forceSc n

lemma Sole.ord (h : o.Sole) (s : Station I) (a) :
    ∃ n, ∀ b x, OrdLE s x ((⊤ : Plate o.lamp).push (o.force n)) (o.duo.cut a b) := by
  obtain ⟨n,h⟩ := h a
  refine ⟨n, fun b x => ?_⟩
  apply OrdLE.cheap
  intro i X
  change ((o.force n i).app _).push ⊤ ≤ _
  rw [Mor.push_top]
  exact h b i X

variable [Serre.Available.{0}] {e : Edict M D ι} [AddCommGroup D]

lemma Sole.stops [OpenWater] [HarborCore] (h : o.Sole) (k : Keystone e o)
    {z} (u : Valuable e.st e.head z) (r : o.Rules e.st z) :
    ∃ n, o.Stops e.st z n := by
  obtain ⟨n,hn⟩ := h.ord e.st z.tag.yaw
  let d : Scalars o.lamp := fun i => (o.ink i).forceSc n
  have comp : Compat e.st d := .of_forall fun i => (k.aboard.full i).wr.forceSc n
  let A : Plate o.lamp := ⊤
  have ord : OrdLE e.st z.tag.width (A.push d) (o.rate z true) := hn true _
  let eco := HarborCore.reckon k.aboard.sail.anchor u.swarm r.auth
  refine ⟨n, le_trans ?_ ((haze.cut_le ..).mpr (eco.order ord))⟩
  refine le_trans ?_ ((haze.cut_le ..).mpr (eco.push A comp).2)
  let m := fun i => (d i).app (o.obj z.box i)
  have eq i : (o.ink i).foot (o.obj z.box i) n = (m i).push ⊤ :=
    (Mor.push_top _).symm
  simp_rw [ridge.cut, eq, Fuse.cut_push]
  exact Mor.push_mono _ ((haze.cut_le ..).mpr eco.top.2)


end Office
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}

variable [AddCommGroup D]

namespace Arena

structure Manor (a : Arena x t s U f D ι) : Prop extends a.Estate where
  sole : a.office.Sole
  soleEP (c : a.Trail) : c.office.Sole

structure Agen (a : Arena x t s U f D ι) : Prop extends a.Manor where
  apart (k : a.Trail) {n : ℕ} {d : Fin n → D} : a.old.apart d → k.edict.apart d

namespace Manor
variable {a : Arena x t s U f D ι}
variable (h : a.Manor)
include h

variable [OpenWater] [HarborCore]

lemma tight {z} (u : Valuable a.old.st a.old.head z) :
    a.office.Tight a.old.st z :=
  let r := h.writesOld.laws.rules u
  ⟨r,h.sole.stops h.key u r⟩

lemma tightEP (c : a.Trail) {z} (u : Valuable c.edict.st c.edict.head z) :
    c.office.Tight c.edict.st z :=
  let r := (h.writesEP c).laws.rules u
  ⟨r,(h.soleEP c).stops (h.ep c) u r⟩

lemma roof (β : a.Ballot) : a.office.Roof (a.edict β) a.sleeve :=
  h.toEstate.roof β fun _ hz => (h.tight (Lit.valuable rfl h.key.basic.heading hz)).stops

end Manor
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
