module

public import OAI.NumberTheory.Langlands.LatticeModifications.LooseSeed

/-!
# Bare Port: definitional windows

A shortcut when auditing definitions of the stations, syntax parameters,
and evaluations.
No hypotheses such as Age here (they matter e.g. to know a packet
reads *within* length bounds).

Read also:
* `../Raw`: Pkt, matrix formulas and multiplication.
* `../PIT/Machine`: MX are matrices at each year (mask singleton here).
* `../PIT/SceneGrain`: Grain/Shoot, Grove/Hedge (seed syntax).
* `../Bonus/Contract`: Bonus.Port. `../LooseSeed`: Loose variants.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Dictionary

open PIT Supply _root_.CategoryTheory DG
open scoped Ac

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable (P : Bonus.Port K T)

lemma machine : P.M = {
    bench i := (P.x i).bench
    R i := (P.x i).gear (P.m i)
    Mask _ := Unit } := rfl

lemma viewer : P.v = {
    lamp i := (P.x i).lamp
    mask _ := () } := rfl

abbrev st : Station I where
  U := P.U
  K i := (P.m i).tray.kit
  s i := (P.m i).scale
  F := P.F
  pad := 0
  batch := 5
  trim := RoleSpare P.U
  starts i := (P.m i).tray.kit.Struck P.F 3

abbrev wharf : Wharf P.M where
  st := st P
  roles i := (P.x i).rolesTest
  region i := (P.x i).regionTest
  guard := .any _

abbrev stamp : Stamp P.M where
  mark i := (P.m i).tray.mark P.F
  aux i := (P.x i).stampAux ((P.m i).scale.payment ((P.m i).tray.mark P.F))

variable (q : Batch P.M.N)

/-- Annual value before through-image. -/
def val (i : I) (j : (q i).idx) : (P.x i).bench.N :=
  let x := (q i).term j
  x.aux ⊗ₒ ((P.x i).gear (P.m i)).v x.g

lemma obj :
    P.v.obj q = fun i =>
      (P.x i).lamp.eye.view ((P.x i).bench.F (bipro (val P q i))) := rfl

lemma map (r : Batch P.M.N) (f : MX P.M q r) (i : I) :
    P.v.map f i =
      (P.x i).lamp.eye.view.map (∑ j, ∑ k,
        (P.x i).bench.F.map (bipro.proj (val P q i) j) ≫ₐ
        Ent.eval ((f.val i ()).at j k) ≫ₐ
        (P.x i).bench.F.map (bipro.incl (val P r i) k)) := rfl

variable [Serre.Available.{0}]

lemma hedge : P.H = {
    st := st P
    roles i := (P.x i).rolesSeed
    region i := (P.x i).regionSeed
    guard := .any _ } := rfl

lemma bill : P.bill = {
    edict := bare (wharf P) P.v
    reader := P.v.reader P.U
    grove := P.H.grove
    stamp := stamp P } := rfl

lemma tester (π) : stock P π = ⟨wharf P, P.v, π⟩ := rfl

lemma heart :
    P.heart = glass P.U (fun i => (P.x i).lamp.H) := rfl

/-- Stamp batch (one term: marker word with normalizing auxiliary). -/
abbrev marker : Batch P.M.N :=
  Batch.word (fun i => ((stamp P).mark i).word) (stamp P).aux

abbrev pre (a : Grain P.M.N) : Batch P.M.N := (marker P).mul a.box

/-- Common formula. `B` is the tester program ruling packet/arrow syntax.
`loose` says to require annual nonnegativity within the live condition. -/
def evaluation (B : Program P.M P.U Idle P.F) (loose : Bool)
    (G : Graph) (a : G.Obj → Grain P.M.N)
    (shoot : ∀ {v w}, G.edge v w → Shoot P.M (a v) (a w)) :
    Roll G B.Packet P.heart.C where
  live v p :=
    let positive := P.F.White (0 + (a v).width + p.val.tag.width)
    if loose then positive ∧ YearNN P.U ((pre P (a v)).mul p.val.box)
    else positive
  obj v p := (P.U.ranked _).totalObj (P.v.obj ((pre P (a v)).mul p.val.box))
  map v {_ _} f := (P.U.ranked _).totalMap _ _ (P.v.map ((B.rep f).wl (pre P (a v))))
  stroke e p := (P.U.ranked _).totalMap _ _
    (P.v.map (((shoot e).mx.wl (marker P)).wr p.val.box))

variable (π : (I → Tokens) → Prop)

lemma economy : P.bill.roll = evaluation P P.bill.edict.program false P.bill.seeds
    (fun v => v.1.val) (P.H.grove.shoot _) := rfl

lemma bonus : P.roll = evaluation P P.bill.edict.program false P.seed
    (fun v => v.val) (fun e => e.shoot) := rfl

lemma full : roll P π = evaluation P (stock P π).book false P.seed
    (fun v => v.val) (fun e => e.shoot) := rfl

lemma loose : rollL P π = evaluation P (stock P π).bookL true P.seed
    (fun v => v.val) (fun e => e.shoot) := rfl

lemma both : rollLL P π = evaluation P (stock P π).bookL true P.seedL
    (fun v => v.val) (fun e => e.shoot) := rfl

end Dictionary

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
