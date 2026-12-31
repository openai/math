module

public import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Span.Angle
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded

/-!
# Through an evaluation appointment at H⁰

Use when a square (`Span.Angle.Square`) is earned: we can even
transport measurements through a particular kind of appointment on
each side. These involve identifications of H⁰-values in the station
frames.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Span.Angle

open _root_.CategoryTheory DG ULPlan Supply Emission PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

private lemma finish {H : Heart} {Y : Mint H} (v : Y.Tails)
    {A B C : Y.metal.C.triCat.ac} (i : Mor A B) (g : Mor A C)
    {L R : H.C} (a : Mor B (Y.rise L)) (b : Mor C (Y.rise R))
    (j : Mor R L)
    (e : i ≫ₐ a = g ≫ₐ b ≫ₐ Y.rise.map j) :
    Y.H0.map i ≫ₐ Y.H0.map a ≫ₐ (v.settle.app L).hom =
    Y.H0.map g ≫ₐ (Y.H0.map b ≫ₐ (v.settle.app R).hom) ≫ₐ j := by
  rw [← Mor.seq_assoc, ← AF.map_seq, e, AF.map_seq, AF.map_seq,
      Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc]
  exact congrArg (fun u => Y.H0.map g ≫ₐ Y.H0.map b ≫ₐ u) (v.settle.natural j)

variable {I : Type} {T : Theme I} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable (P : Span K T) (c : Seal.Mode) (Y : Mint P.left.heart)

abbrev leftMeter :
    P.left.bill.studio.Gauge P.F.cone c P.left.heart :=
  ⟨.id _,Y⟩

abbrev rightMeter :
    P.right.bill.studio.Gauge P.F.cone c P.left.heart :=
  ⟨.id _,Y⟩

variable {P c Y} (a : P.Angle c)
  (l : (leftMeter P c Y).Ready) (r : (rightMeter P c Y).Ready)
  (p : P.left.bill.test.Packet)

abbrev Pulse :=
  a.Spark (leftMeter P c Y).ink l.chart r.chart p

lemma flash (h : a.Square) (one : P.left.bill.test.rank p = 1) :
    Nonempty (a.Pulse l r p) :=
  h (leftMeter P c Y).ink
    (l.tails.toGood.withView (AF.scales_id _)) l.chart r.chart p one

abbrev D := acFunctor a.φ.hom.h

variable {a l r p}

/-- H⁰ viewer change. -/
def flashback (k : a.Pulse l r p) :
    AI (a.D.seq ((rightMeter P c Y).Γ (a.here p))) ((leftMeter P c Y).Γ p) where
  app X := Y.H0.iso (acIso (k.iso.app X))
  natural := by
    intro x y f
    let u : x ⟶ y := f
    have e := k.iso.hom.naturality u
    change Y.H0.map _ ≫ₐ Y.H0.map _ = Y.H0.map _ ≫ₐ Y.H0.map _
    rw [← AF.map_seq, ← AF.map_seq]
    exact congrArg Y.H0.map e


theorem flashes (k : a.Pulse l r p) (v)
    (ae : ∀ᶠ i in P.U.f,
      P.right.x.yearSight P.U P.F P.n (a.j.obj v) (a.here p) i =
      P.left.x.yearSight P.U P.F P.m v p i)
    (hv : P.left.bill.roll.live v p) :
    ((flashback k).app ((P.left.A.gen c).obj v)).hom ≫ₐ (l.snap v p hv).hom =
      ((rightMeter P c Y).Γ (a.here p)).map (a.ferries v).hom ≫ₐ
      (r.snap (a.j.obj v) (a.here p) (a.live p v hv)).hom ≫ₐ
      (rankedJump ae).hom := by
  obtain ⟨_,e⟩ := k.pinned v
  let Y' := (leftMeter P c Y).ink
  exact finish (Y := Y) l.tails (k.iso.hom.app _) ((a.R Y' p).map (a.ferries v).hom)
    (l.step v p hv).hom (r.step (a.j.obj v) (a.here p) (a.live p v hv)).hom (rankedJump ae).hom
    (e hv _)

variable (a)

/-- Even the literal annual wires. Use assuming a matched stamp. -/
def Dollar : Prop := ∀ (p : P.left.bill.test.Packet) v, ∀ᶠ i in P.U.f,
  P.right.M.value (P.right.bill.plate (a.j.obj v) (a.here p).val).box i =
  P.left.M.value (P.left.bill.plate v p.val).box i

lemma dollar (b : P.left.bill.Cast) (m : P.y.StampAE P.U P.F P.m P.n) : a.Dollar := by
  intro p v
  have c : ∀ᶠ i in P.U.f,
      (P.left.M.R i).Covers (P.right.M.R i) (P.left.H.st.K i).tokens :=
    a.incl.covers
  have h := (b.marked v p).toClear.holds
  apply (c.and (m.and h)).mono
  intro i s
  have e : (P.left.bill.plate v p.val).box i =
      (P.right.bill.plate (a.j.obj v) (a.here p).val).box i :=
    congrArg (fun q => (Pkt.mul q ((P.left.bill.grove.sheet v).box i)).mul (p.val.box i)) s.2.1
  symm
  exact (Machine.same_wire (M := P.left.M) (R := P.right.M.R) s.1 s.2.2).trans
    (congrArg (P.right.M.wire i) e)

end OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Span.Angle
