module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Crossing.Beacons
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tarmac

/-! # Reaching between the stamps -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG

section
variable {T A : Type*} [Category* T] [Category* A] {G : Graph}

def freshen {R S : Roll G T A} (e : R.Match S)
    (f : ∀ i, ∀ {x y}, (x ⟶ y) → (R.obj i x ⟶ R.obj i y))
    (g : ∀ i, ∀ {x y}, (x ⟶ y) → (S.obj i x ⟶ S.obj i y))
    (hf : ∀ i, ∀ {x y} (k : x ⟶ y), R.live i x → R.live i y → f i k = R.map i k)
    (hg : ∀ i, ∀ {x y} (k : x ⟶ y), S.live i x → S.live i y → g i k = S.map i k) :
    ({ R with map := f } : Roll G T A).Match { S with map := g } where
  live := e.live
  iso := e.iso
  edge := e.edge
  test i _ _ k u v := by
    dsimp only
    rw [hf i k (e.live u) (e.live v), hg i k u v]
    exact e.test i k u v
end

variable {I : Type} [Serre.Available.{0}]
namespace Crossing
variable {f : Starlight} {U : UFrame I} (r : Crossing f U)
variable [DayLaw] [Forge.DialLaw]
open Probe

abbrev v₁ := (f.years I).viewer r.m
abbrev v₂ := (f.years I).viewer r.n

abbrev shoot : Punch r.B₂ r.B₁.seeds (Line ℚ (r.F.daylot r.s).degree) :=
  ⟨r.seeds,r.target.ruler⟩

abbrev Kite := PIT.Kite _ r.B₂.stamp r.target.stamp

abbrev Opens (k : r.Kite) :=
  k.OpenSky r.B₂.edict.st r.v₂.lamp r.B₂.outer

lemma taut : r.shoot.Taut :=
  r.new.prod.toStocked.taut r.new.aboard.pad r.tgt.calibrated.toRuns

lemma placed : r.shoot.placed r.B₂.stamp 1 :=
  (r.new.atMark.placed r.new r.tgt.calibrated.accepts).pre r.seeds

lemma loft [Bare.Hand] {k : r.Kite} (o : r.Opens k) :
    r.shoot.Loft r.v₂ k :=
  r.new.clearView.loft r.taut r.placed r.tgt.toPlaced o

abbrev slant :
    ((r.target.roll r.B₂).pre r.seeds).Match (r.source.roll r.B₁) :=
  r.slider.view (r.src.loaded r.old.prod.toSetup) r.v₁
    (r.F.plain_live _ r.aug.face r.aug.slots)

abbrev leftFilm := r.left.fol.studio.film r.tr
abbrev rightFilm := (r.right.fol.studio.film r.tr').pre r.seeds

lemma high : r.leftFilm.High :=
  fun x => r.src.high r.old.prod.toStocked r.F.window_enters x

variable [Bare.Hand] {k : r.Kite} (o : r.Opens k)

abbrev slanted :
    (((r.target.reset r.B₂).roll r.B₂).pre r.seeds).Match (r.source.roll r.B₁) :=
  (r.loft o).matchRoll.trans r.slant

variable [CastLaw]
def align : r.rightFilm.Match r.leftFilm :=
  freshen (r.slanted o) r.rightFilm.map r.leftFilm.map
    (fun i {x y} f => r.new.prod.toStocked.cast.map (r.seeds.obj i)
      (p := r.tr'.f.obj x) (q := r.tr'.f.obj y) (r.tgt.calibrated.go f))
    (fun i {x y} f => r.old.prod.toStocked.cast.map i
      (p := r.tr.f.obj x) (q := r.tr.f.obj y) (r.src.calibrated.go f))

end Crossing

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
