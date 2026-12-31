module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Fits.Extra
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PlaysLaw.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Printing
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Plank.PlankCover
import OAI.NumberTheory.Langlands.DMapSummit
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Two impressions at a spot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-!
We already compared measuring through a common matrix on a paid footing.
Recovery markers may instead read at **another** point of the paid cone.
Use a new stencil around that spot and print a common marked price through
that stencil.
-/

open DG _root_.CategoryTheory Collapse Lab PIT Wall Chord
open scoped NNRat

variable {σ : Type} {L : Lab σ} {A : Scene L} {d : Direction L}

/-- Shared price venue for two marked seed representations. -/
def Scene.Passbook.Coincide (p q : A.Passbook d) (z : d.desk.ι → ℂ) : Prop :=
  ∃ (C : DGCat.{0}) (_ : Stable C) (P : Price C.triCat)
    (f : C ⟶ p.till.home.C) (g : C ⟶ q.till.home.C) (x : A.seed.Rep C.Obj),
    DMap.Shows f P (p.till.home.P.price z) 1 ∧
    DMap.Shows g P (q.till.home.P.price z) 1 ∧
    Nonempty (x.post f.h ≅ p.seed) ∧ Nonempty (x.post g.h ≅ q.seed) ∧
    ∀ e, ∃ a : Mark C, a.BacksMap (p.till.mark e) f ∧ a.BacksMap (q.till.mark e) g

section
variable {C D : DGCat.{0}} [Stable C] [Stable D] {F : C ⟶ D}
    {P : Price C.triCat} {Q : Price D.triCat}
    (s : DMap.Shows F P Q 1) {X : C.Obj} {Y : D.Obj} (i : DMap.obj F X ≅ Y)

include s i

private lemma sameMass :
    Q.mass Y = P.mass X :=
  (Q.mass_iso i.symm).trans ((s.mass X).trans (one_mul _))

private lemma sameIoc {a b} :
    Q.Ioc a b Y ↔ P.Ioc a b X :=
  ⟨fun h => ⟨s.high_iff.mp (Q.high_iso h.1 i.symm), s.low_iff.mp (Q.low_iso h.2 i.symm)⟩,
   fun h => ⟨Q.high_iso (s.high_iff.mpr h.1) i, Q.low_iso (s.low_iff.mpr h.2) i⟩⟩

private lemma sameCost {m : Mark C} {n : Mark D} (b : m.BacksMap n F) :
    Q.cost (n.arrow Y) = P.cost (m.arrow X) := by
  obtain ⟨j,h⟩ := b X
  rw [← Q.cost_iso_comp i.hom, n.naturality, Q.cost_comp_iso,
    ← h, Q.cost_comp_iso, s.cost, one_mul]
end

lemma Scene.Passbook.Coincide.vests {p q : A.Passbook d}
    (eq : p.Coincide q d.cone.base) : p.Vests q := by
  intro a K δ x
  obtain ⟨C,H,P,f,g,t,u,v,⟨i⟩,⟨j⟩,h⟩ := eq
  obtain ⟨m,r,s⟩ := h d.desk.top
  let i := Graph.Rep.isoAt i a
  let j := Graph.Rep.isoAt j a
  exact
    { band := (sameIoc v j).mpr ((sameIoc u i).mp x.band)
      mass := ((sameMass v j).trans (sameMass u i).symm).trans_le x.mass
      loss := ((sameCost v j s).trans (sameCost u i r).symm).trans_le x.loss }

theorem Studio.Correct.validCone {ι σ : Type} [Finite ι] [Fintype σ]
    {U : Studio ι} {n} (v : U.Correct n)
    {s : Stencil σ ι} (w : s.Full) (g : ∀ i, U.test.cone.Pos (qr (s.dir i))) :
    U.Valid s.cone n := by
  have e := w.enters_of_dir (fun i => (g i).nn)
  obtain ⟨d,_,⟨P⟩⟩ := v.rich.pencil s g
  refine ⟨v,?_,σ,inferInstance,d,s,P,w.covers,v.high P e⟩
  intro z hz
  obtain ⟨_,h,rfl⟩ := w.covers hz
  exact e.maps h

lemma Studio.Correct.validSpot {ι : Type} [Finite ι] {U : Studio ι} {n} (v : U.Correct n)
    {z} (hz : z ∈ U.test.cone.tube) :
    ∃ W : Lab ι, U.Valid W n ∧ z ∈ W.tube := by
  obtain ⟨p,hp,pr,pt⟩ := Plank.exists_cover hz
  exact ⟨_, v.validCone hp.stencil (fun i => pr _ i.property), pt⟩

namespace Teller.Berth.On

variable {I D : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {Y : Mint b.B.reader.heart}
    {n : ℕ}
    [CanvasLaw] [CastLaw] (u : b.On n) (y : Y.Good 1)

include u y

lemma impressedEquipped [ReliefAPI] [SquareAPI] [CureAPI]
    [Test.PushLaw] [Test.SlabLaw] [Price.InitialAPI]
    (p : b.Paid) :
    letI : Module ℚ≥0 P.dir.desk.E := inferInstanceAs (Module ℚ≥0 P.E)
    (b.tillOver Y (u.prices y).feasible).Equipped n := by
  exact (Counter.FullBond.covenant p u.polished.rich).equipped _ y.metal.complete

lemma coincide [PlayLaw] [SparkLaw]
    {A : Scene (orthant σ)} (i : A.seed.Map b.B.seeds)
    {z} (hz : z ∈ P.cone.tube) :
    (b.passbook A i).Coincide (b.logOver i Y (u.prices y).feasible) z := by
  rw [← u.cone] at hz
  obtain ⟨W,w,hz⟩ := u.studio.toCorrect.validSpot hz
  have x := (Heart.master b.B.reader.heart).toGood
  let m : Seal.Mode := .finite
  rw [b.passbook_eq _ _ u.fea]
  refine ⟨_, inferInstance, _, _, _, ((b.B.scene W).gen m).pre i,
    (w.look m x).shows hz, (w.look m y).shows hz,
    ⟨Graph.Rep.isoPre (w.look m x).gen.some i⟩,
    ⟨Graph.Rep.isoPre (w.look m y).gen.some i⟩, fun e => ?_⟩
  obtain ⟨a,t⟩ := (u.spark e).thrust w x m
  exact ⟨a,t.square w x (u.spark e),t.square w y (u.sparks y e)⟩

end Teller.Berth.On

open Supply Emission Wall

namespace Teller.Deposit

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {w : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide w m) P}
    {b : x.Buttons} {j : ℕ → ℕ}

theorem Fits.reprise [CanvasLaw] [CastLaw] [PlayLaw] [SparkLaw]
    [ReliefAPI] [SquareAPI] [CureAPI] [Test.PushLaw] [Test.SlabLaw] [Price.InitialAPI]
    [DayLaw] [AngleLaw] [DepositLaw] [ImprintLaw]
    (h : D.Fits b j) {Y : Mint D.berth.B.reader.heart}
    (good : Y.Good 1) :
    letI : Module ℚ≥0 P.dir.desk.E := inferInstanceAs (Module ℚ≥0 P.E)
    ∃ p, (D.berth.logOver (A := x.scene U F m) D.door Y p).Plays (F.light j) ∧
      D.passbook.Replay (D.berth.logOver D.door Y p) (F.light j) := by
  let : Module ℚ≥0 P.dir.desk.E := inferInstanceAs (Module ℚ≥0 P.E)
  have u := h.served.on_
  have e := u.impressedEquipped good h.served.paid
  let Q := D.berth.logOver (A := x.scene U F m) D.door Y (u.prices good).feasible
  have r (c) : Q.Reprints D.passbook c (F.light j) := (h.imprinted c good).reprints
  have a : Q.Plays (F.light j) :=
    ⟨e, fun c => ⟨(r c).valid,(r c).sold,fun X => by simpa using e.flat 1 X⟩⟩
  exact ⟨_, a, fun _ => a,
    (u.coincide (A := x.scene U F m) good D.door P.cone.base_mem).vests,
    fun c _ g => ((r c).same g).symm⟩

end Teller.Deposit
end OAI.NumberTheory.Langlands.LatticeModifications
