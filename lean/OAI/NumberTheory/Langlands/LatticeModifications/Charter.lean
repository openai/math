module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flywheel

/-! # Charter API

A stamp-switch criterion for a more general reader than just evaluation on air followed
by cutting. Importantly it does **not** ask the reader to support arbitrary isos on air.
Example in mind: specialization of an air office by a customer's additional
observations on the packet, possibly not invariant under tiny changes. The kites
for such a reader will involve additional choices for transversality to the customer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar

open scoped Ac
open _root_.CategoryTheory DG Punch

variable {I D ι : Type} {M : Machine I}

abbrev Val (e : Edict M D ι) := Valuable (M := M) e.st e.head

abbrev Clear (e : Edict M D ι) := @Guard.OK _ _ e.guard e.st.U

/-- Licensed reading. -/
structure Ticketed (o : Office M D) (e : Edict M D ι) (p q : Sheet M.N D)
    (f : MX M p.box q.box) : Prop where
  source : Val e p
  target : Val e q
  clear : Clear e f
  pass : (o.lease e.st).pass false p q f

/-- Leg carries on air *exactly*, i.e. both cuts push onto their counterparts. -/
structure Hoist [Serre.Available.{0}] (o : Office M D) (s : Station I) (p q : Sheet M.N D)
    (f : MX M p.box q.box) : Prop where
  lifts : Mor.IsIso (o.airMap s f)
  room (k) : (o.airMap s f).push (o.airRoom s p k) = o.airRoom s q k

/-- Cube reads on the larger domain of valuables. -/
structure Pilot [AddCommGroup D] (o : Office M D) (e : Edict M D ι)
    (r : Reader M D) : Prop where
  laws : o.Laws e
  id {p} (h : Val e p) : r.map p p (MX.id _ _) = aid _
  same {p q f g} (a : Ticketed o e p q f) (b : Ticketed o e p q g)
    (h : f.Same e.st.U g) : r.map p q f = r.map p q g
  seq {p q t f g} (a : Ticketed o e p q f) (b : Ticketed o e q t g) :
    r.map p t (f.seq g) = r.map p q f ≫ₐ r.map q t g

variable [AddCommGroup D]

/-- Kite legs. -/
abbrev steady {c d : Batch M.N} (f : Tape M c d) : MX M c d := fun i _ => f.val i

abbrev wing {c d : Batch M.N} (f : Tape M c d) (p : Batch M.N) : MX M (c.mul p) (d.mul p) :=
  steady (f.wr p)

/-- Improved sepia. After whiskering with draft, kite leg that is authorized
and hoists (we know these in the cases of interest) actually reads as iso. -/
structure Vigil [Serre.Available.{0}] (o : Office M D) (e : Edict M D ι)
    (r : Reader M D) (region : Region M) {a b : Stamp M} (w : Kite M a b) : Prop
    extends w.Sepia o e region where
  clear : w.Rig (fun f => Clear e (steady f))
  watch (z : Entry I D) (p : Batch M.N) : Draftable e.st z.width p →
    a.Fits e.st p → b.Fits e.st p →
    w.Rig fun {c d} f =>
      let x := (⟨c.mul p,z⟩ : Sheet M.N D)
      let y := (⟨d.mul p,z⟩ : Sheet M.N D)
      Ticketed o e x y (wing f p) → Hoist o e.st x y (wing f p) → Mor.IsIso (r.map x y (wing f p))

variable {T : Type} [SmallCategory T]
    {B : Playbill M D ι} {G : Graph}

structure Ready (o : Office M D) (X : Punch B G T) (a : Stamp M) : Prop where
  good : X.Good a
  auth {x y} (u : X.Edge x y) (hx : x.Live) (hy : y.Live) :
    Ticketed o B.edict (x.plate a) (y.plate a) (u.map a)

open Filter
open scoped Topology

/-- Overdrive transport given that both stamps are ready. -/
def Boost (o : Office M D) (B : Playbill M D ι) :=
  ∀ {T : Type} [SmallCategory T] {G} (X : Punch B G T) (a : Stamp M) (E : Battery M) {r : ℝ},
    0 < r → Tendsto (fun i => (M.bench i).rank (E i)) B.edict.st.U.f (𝓝 r) →
    Ready o X a → Ready o X (a.overdrive E) →
    ∃ F : AF B.reader.heart.C B.reader.heart.C,
      F.Scales r ∧ Nonempty (((X.roll a).post F.inRoll).Match (X.roll (a.overdrive E)))

structure Charter [Serre.Available.{0}] (B : Playbill M D ι) (o : Office M D) : Prop where
  pilot : Pilot o B.edict B.reader
  pad : 0 ≤ B.edict.st.pad
  vigil {a b} : BankZone B.edict.st.U B.outer → Stamp.Balanced B.edict.st a b →
    ∃ w : Kite M a b, Vigil o B.edict B.reader B.outer w
  boost : Boost o B

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar

namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT Hangar

class CharterLaw : Prop where
  polished [Serre.Available.{0}] {I D ι : Type} {M : Machine I} [AddCommGroup D]
      {B : Playbill M D ι} {L n o} :
    Charter B o → B.Exterior → B.Production L n → B.Polished L n

end OAI.NumberTheory.Langlands.LatticeModifications
