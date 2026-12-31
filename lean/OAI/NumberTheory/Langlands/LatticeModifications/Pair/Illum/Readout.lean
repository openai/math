module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pier

/-! # Reading the lamp -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG Probe

variable {H : Heart} {Y : Mint H}
variable {σ : Type} {d : σ → ℕ} {G : Graph} {C : DGCat.{0}} [Stable C]

/-- Light frames a roll, with a tagged reading at one cell. -/
def Readout (y : Y.Tails) (l : Light C Y.metal d)
    (R : Roll G (Line ℚ d) H.C) (g : G.Rep C.Obj)
    (i t) (u : R.live i t)
    (v : AF C.triCat.ac H.C) (q : IsoA (v (C.triCat.pack (g.obj i))) (R.obj i t)) :=
  ∃ x : Light.Frame l (R.post Y.up) g,
    Tagged _ (paidCell Y l t) (stampCash y x i t u) v q

variable {y : Y.Tails} {l : Light C Y.metal d}
  {R : Roll G (Line ℚ d) H.C} {g : G.Rep C.Obj}
  {i t} {u : R.live i t} {v : AF C.triCat.ac H.C}
  {q : IsoA (v (C.triCat.pack (g.obj i))) (R.obj i t)}

lemma Readout.regauge
    (f : ∀ i, ∀ {x y}, (x ⟶ y) → (R.obj i x ⟶ R.obj i y))
    (hf : ∀ i, ∀ {x y} (k : x ⟶ y), R.live i x → R.live i y → R.map i k = f i k)
    (h : Readout y l R g i t u v q) :
    Readout y l {R with map := f} g i t u v q :=
  h.elim fun x hx => ⟨Illum.regauge x f hf,hx⟩

lemma Readout.forward {J : Heart} {Z : Mint J} {z : Z.Tails}
    {V : AF H.C J.C} (c : Currency y z V)
    (h : Readout y l R g i t u v q) :
    Readout z (Light.post l c.post) (R.post (us V)) g i t u (v.seq V) (V.iso q) :=
  h.elim fun x hx => ⟨c.forward x,(c.tag x i t u).symm.trans (hx.post _)⟩

lemma Readout.pre {G' : Graph} (f : G'.Map G)
    (i : G'.Obj) {u : R.live (f.obj i) t}
    {q : IsoA (v (C.triCat.pack (g.obj (f.obj i)))) (R.obj (f.obj i) t)}
    (h : Readout y l R g (f.obj i) t u v q) :
    Readout y l (R.pre f) (g.pre f) i t u v q :=
  h.elim fun x hx => ⟨x.fpre f,hx⟩

lemma StarFinder.readout
    {I : Type} [Serre.Available.{0}] [RoofLaw] [Db.Law]
    {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I} {c}
    (b : StarFinder f U F m c)
    [Fintype σ]
    {s : Lab.Stencil σ (f.bare U F m c).ι}
    (p : (f.bare U F m c).fol.studio.test.Pencil d s)
    (i t) (u : (f.bare U F m c).fol.roll.live i (p.f.obj t)) :
    Readout b.ready.tails (b.flashLight p) ((f.bare U F m c).fol.studio.film p)
      (f.bare U F m c).gen i t u
      (b.focus.Γ (p.f.obj t)) (b.ready.snap i (p.f.obj t) u) :=
  ⟨b.reelFrame p,b.tagged p i t u⟩

lemma Pier.reads
    {I : Type} [Serre.Available.{0}] [DayLaw] [CastLaw] [RoofLaw] [Db.Law]
    {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I} {s c}
    (p : Pier f U F m s c) (a : StarFinder f U F m c)
    (i t) (u : (f.bare U F m c).fol.roll.live i (p.tr.f.obj t)) :
    Readout a.ready.tails (p.lamp a) p.roll (f.bare U F m c).gen i t u
      (p.gaze a t) (a.ready.snap i (p.tr.f.obj t) u) := by
  have w := (a.readout p.tr i t u).regauge (fun i {_ _} g =>
    (f.bare U F m c).fol.bill.reader.map _ _ (p.raw.nav (f.bare U F m c).fol.bill i g))
    (fun i {x y} g => p.age.choose_spec.prod.toStocked.cast.map i
      (p := p.tr.f.obj x) (q := p.tr.f.obj y) (p.valid.calibrated.go g))
  exact w

lemma read_spots [Fintype σ] [SealLaw] [PricingAPI] [PrismLaw]
    {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode} {F : (A.sec m).C ⟶ C}
    (ha : A.Ready) {g : A.seed.Rep C.Obj}
    (w : (A.gen m).post F.h ≅ g) {c : Lab.Stencil σ ι} (hc : c.Covers L)
    {j : Light (A.sec m).C Y.metal d}
    {R S : Roll A.seed (Line ℚ d) H.C}
    (e : S.Match R) (h : R.High) {r s}
    (h₁ : j.Shines L c (A.sec m).P.price r)
    (h₂ : Light.Shines (F ≫ l) L c (A.sec m).P.price s)
    {i} {u : R.live i t}
    {v₁ p q}
    (x : Readout y j R (A.gen m) i t u v₁ p)
    (z : Readout y l S g i t (e.live u) v q) :
    Spots ⟨acFunctor F.h,acIso (Graph.Rep.isoAt w i)⟩
      v₁ v p q (isoA (e.iso i t u)).symm := by
  obtain ⟨a,x⟩ := x
  obtain ⟨b,z⟩ := z
  obtain ⟨k⟩ := ha.lampSquare y.metal w (h.positive Y) a
    (b.usingMatch (e.post Y.up)) hc h₁ h₂
  exact (paid_lamp y e k i t u).tag x.symm z.symm


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
