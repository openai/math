module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cabin
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.SplitExact
import OAI.NumberTheory.Langlands.AFExact

/-! # Paid frame service -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {a : ℚ} {t : XP.Narrow (f.years I)}



section
variable (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I)
variable (c : Seal.Mode) (t : XP.Narrow (f.years I)) (a : ℚ)

local notation "X₁" => f.paid U F m c t a

/-- Input seam. -/
structure Moonlight (d : ℕ) : Prop where
  cabin : Cabin X₁ d
  mono : Nonempty ((X₁).fol.Monocle (t.office F a m))
  admits :
    ((t.office F a m).lease (X₁).edict.st).Admits (X₁).edict
  calm (R : f.Roll U) (b : MoonFinder f U F m c t a)
      (x : (X₁).Seed) (p) (h : (X₁).fol.roll.live x p) :
    R.stock.ctrl.Supports ⊥ (X := b.focus.full x p h) (b.focus.l.row x p h).range
  whole (b : MoonFinder f U F m c t a)
      (x : (X₁).Seed) (p) (h : (X₁).fol.roll.live x p) :
    (show (X₁).D from x.2) + (X₁).fee p = 0 → (b.focus.l.row x p h).IsIso

end

namespace Moonlight
local notation "X₁" => f.paid U F m c t a

variable [Stock.StepLaw] [CastLaw]
variable {d : ℕ} (v : Moonlight f U F m c t a d)
variable (b : MoonFinder f U F m c t a)
include v



lemma tracks (g : (X₁).fol.Monocle (t.office F a m)) : g.liner.Tracks := by
  let R : f.Roll U := Stock.step ..
  refine g.tracks v.cabin.prod.toStocked v.admits (fun i h => ?_)
  have sh : ShortExactA i i.range.proj := ⟨h,i.exact_range,i.range.proj_epic⟩
  obtain ⟨s,hs⟩ := Stock.Sound.split (W := R.stock) _ i.range.proj_epic
  obtain ⟨r,hr,_⟩ := sh.left_of_right_split s hs
  exact ⟨r,hr⟩

omit [Stock.StepLaw] in
lemma films : b.focus.Films := by
  intro x p q g go hp hq
  unfold Focus.frame
  erw [← Mor.seq_assoc,b.focus.ready.beam x _ hp hq,
    Mor.seq_assoc (b.focus.ready.snap x p hp).hom,
    Mor.seq_assoc (b.focus.ready.snap x p hp).hom (b.focus.l.row x p hp),
    v.cabin.prod.toStocked.cast.map x go hp hq]
  apply congrArg ((b.focus.ready.snap x p hp).hom ≫ₐ ·)
  exact b.glass.v.lease_natural _ _ _ (v.cabin.prod.toSetup.pass_packet v.admits hp hq go)

omit [Stock.StepLaw] [CastLaw] in
lemma wax : b.Wax :=
  fun x p h eq => (IsoA.hom_isIso _).seq (v.whole b x p h eq)


lemma lens (w : f.W.Inert) : Nonempty (Lens b.focus) := by
  let R : f.Roll U := Stock.step ..
  let x := (X₁).root
  suffices ∀ p h, Nonempty (ReelCell b.focus p h) from
    ⟨⟨fun p h => (this p h).some⟩⟩
  intro p h
  obtain ⟨s,eq⟩ := (R.inert (fun _ => w)).sub (v.calm R b x p h)
  have im := R.scales.exact.map_monic s.incl_monic
  have mon := Focus.mono (g := b.focus) (v.tracks _) x p h
  have rng : (R.stock.F.map s.incl).range = (b.focus.frame x p h).range :=
    eq.trans ((b.focus.ready.snap x p h).hom_epic.range_seq _).symm
  exact ⟨⟨_,_,im.iso mon rng,s.incl_monic,im.iso_hom mon rng⟩⟩

variable [ProjectorLaw]

lemma produces : Nonempty (MoonFinder f U F m c t a) :=
  let g := v.mono.some
  ⟨⟨g,((ProjectorLaw.run v.cabin).start _ (v.tracks g)).some⟩⟩

lemma movie (w : f.W.Inert) (r : Routes X₁ d) : Cinematic b.focus :=
  (ProjectorLaw.run v.cabin).shoot b.focus w r (v.tracks _) (v.films b) (v.lens b w)


end Moonlight

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
