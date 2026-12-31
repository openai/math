module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Trim
public import OAI.NumberTheory.Langlands.Elastic
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestPaint
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
import OAI.NumberTheory.Langlands.LatticeModifications.Domestic
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Clan
import OAI.NumberTheory.Langlands.TrimProof
import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Coupled.Twin
import OAI.NumberTheory.Langlands.LatticeModifications.SunDial

/-! # Authenticity at a full station -/

@[expose] public section

noncomputable section


-- Control defeq costs for nested venues/rolls.
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Bonus.Port.Extension

open _root_.CategoryTheory DG Emission PIT Supply Licence FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {e : P.Extension}


variable [CanvasLaw] {s : ℕ → ℕ}

/-- Full licence over the authentic tester. -/
structure Full (P : Port K T) (e : P.Extension) (s : ℕ → ℕ) : Prop where
  sibling (m) : Nonempty (P.Sibling m e)
  agree {m} (z : P.Sibling m e) {i j} {f g : P.Edge i j} :
    e.bonus f = e.bonus g → z.arrow f = z.arrow g
  zero {m} (z : P.Sibling m e) {i j} {f : P.Edge i j} :
    e.bonus f = 0 → z.arrow f = 0
  free_policy : (stock P FullTest.free).Arsenal s
  over {π} (armed : (stock P π).Arsenal s) {m} (z : P.Sibling m e) (Y : Mint P.heart) (y : Y.Good 1) :
    let V := P.A.sec m
    let R := (FullTest.roll P π).post Y.up
    Elastic (P.F.degrees s) (stock P π).test P.seed Y.metal
      R m V.C V.P.price z.seeds ∧
    ∀ q, P.H.Patch q →
      Elastic (P.F.degrees s) (stock P π).test (P.trim q) Y.metal
        (R.pre (P.trimMap q)) m V.C V.P.price (z.seeds.pre (P.trimMap q))

open Supply.Face

theorem intoLease
    (v' : P.bill.studio.Valid P.F.cone (P.F.light s))
    (green : ∀ m, P.H.grove.Green (P.A.gen m))
    (h : e.Certified) {π} (b : FullTest.Pair P s π) {m} (z' : P.Sibling m e) :
    Lease (studio P π) P.F.cone (P.F.light s) m (P.A.sec m) z'.seeds ∧
    Licence.Axis (P.F.degrees s) (studio P π).test := by
  have fam m : P.Family m :=
    ⟨v'.ready,v'.tiny m,⟨fun _ => Complex.I,fun _ => by simp⟩⟩
  let Y := P.heart.mint
  have y : Y.Good 1 := P.heart.master.toGood
  have u : Coupled (P.F.degrees s) (small P).test (studio P π).test
      (small P).roll (studio P π).roll := by
    obtain ⟨l,r,h,_,⟨a⟩,⟨b⟩⟩ := b.shared
    refine ⟨_,l,r,?_,?_,_,h,⟨a.trans b⟩,⟨b⟩⟩
    · intro x
      rw [Lab.Stencil.label,window_mat,extendTo_self]
      exact zero_add _
    · intro z
      rw [window_route, route_self]
      rfl
  have v := b.validSmall
  obtain ⟨k,j⟩ := u.symm.twin b.valid v m
  obtain ⟨w,z,i,p⟩ := per_mode (green m).basic.coherent v' (fam m) z' h y
  let B := e.scene Y w
  have n := z.see m
  have t := v.look m y
  have r := v.ready
  have a := (Test.clean v.rich.resolves).unique v.toCorrect.positive
    (v.toCorrect.shadow y) (h.draws Y 1 y)

  let A := (small P).stage P.F.cone
  let f := A.go m (B.sec m).P.price (B.gen m)
  have g : A.At m (B.sec m).P.price (B.gen m) 1 f :=
    (r.lift (fun _ => z.complete m) (fun _ hz => m.complete (z hz)) n.shows (r := 1)
      (by
        rw [one_mul]
        exact (t.of_iso a.some).of_iso n.gen.some.symm)).1
  have : IsIso f :=
    r.iso_of_split z (.id _) g (A.gen m) g.gen.some (Iso.refl _)
  have j' := (j.post g.shows).of_iso g.gen.some
  have j'' := (j'.post p.shows).of_iso p.gen.some
  rw [one_mul,one_mul] at j''
  exact ⟨⟨b.valid, (k ≪≫ asIso f) ≪≫ i, j''⟩,u.symm.axis⟩

theorem extendFull
    (v' : P.bill.studio.Valid P.F.cone (P.F.light s))
    (green : ∀ m, P.H.grove.Green (P.A.gen m))
    (stocked : (stock P free).Arsenal s)
    (pairs : ∀ π, (stock P π).Arsenal s → FullTest.Pair P s π)
    (h : e.Certified) : Full P e s := by
  have fam m : P.Family m :=
    ⟨v'.ready,v'.tiny m,⟨fun _ => Complex.I,fun _ => by simp⟩⟩
  refine ⟨fun m => (fam m).exists_sibling h.toAccounted, ?_, ?_, stocked, ?_⟩
  · intro m z _ _ _ _
    exact (fam m).agree z h.toAccounted
  · intro m z _ _ _
    exact (fam m).zero z h.toAccounted
  intro π armed m z' Y y
  have b := pairs π armed
  obtain ⟨⟨_,k,j⟩,ax⟩ := intoLease v' green h b z'
  have k' := (b.valid.stretches ax rfl y m).push j.shows j.gen
  exact ⟨k'.elastic, fun q t =>
    k'.elastic_pre (trim_resolves q h.toAccounted z' (fam m) (green m) t)⟩

variable [EdenLaw] [ZenithLaw] [CastLaw]

theorem full [PaintLaw] {p d} (a' : P.x.Age P.U p s d P.F P.m) (h : e.Certified) :
    Full P e s :=
  extendFull (ZenithLaw.polished a').toProduction.valid a'.green
    (PaintLaw.freeArsenal P a') (fun _ => PaintLaw.armed P a') h

/-- Authenticity at all age-qualified stations. -/
theorem exists_full [Bonus.Law] [PaintLaw] {p d}
    (a : P.x.Age P.U p s d P.F P.m) :
    ∃ g : P.Extension, g.Certified ∧ Full P g s := by
  obtain ⟨g,h⟩ := Law.certified P ⟨_,_,_,a⟩
  exact ⟨g,h,full a h⟩

end Bonus.Port.Extension

end OAI.NumberTheory.Langlands.LatticeModifications
