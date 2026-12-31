module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.SpoolFly
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Keys
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet.Group
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.CarryBack

/-!
# Final wage at an unfolded price venue

On an unfolding spool, there is already a canonical horizontal wage:
through width-sampling (scan).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open CategoryTheory.Langlands

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory DG
open Wall Wall.Ordnance
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I Kyr : Type} {U : UFrame I} {V : UFrame Kyr}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}

variable [Serre.Available.{0}]
    (r : Spool x U V)

abbrev finale (g : Face) (a : b.Snap) (c : Seal.Mode) :=
  (r.hall g a).sec c

abbrev pass (g : Face) (a : b.Snap) (c : Seal.Mode) (j : Kyr) :=
  (r.years.scenes r.split g (r.records a) j).sec c

abbrev rush (p₀ : a.Photo) (c : Seal.Mode) (j : Kyr) :
    p₀.stage.book.Bounty (r.pass p₀.g a c j) :=
  (r.shot p₀ j).bounty c

abbrev bill (p₀ : a.Photo) (c : Seal.Mode) : p₀.stage.book.Bounty (r.finale p₀.g a c) :=
  (ChartBook.Bounty.group V (r.rush p₀ c)).back (r.scan p₀.g a c) 1

variable {r} [LocalCore C] [SemTensor C] [TailTensor C] [PrintLaw] [AlbumLaw]

namespace Turning

variable (h : r.Turning border)
include h

theorem fleet (hp : p₀.Admitted border) (c : Seal.Mode) :
    ChartBook.Bounty.Fleet V (r.rush p₀ c) (tariff (p₀.g.light r.grade)) := by
  let := h.inner
  refine ⟨?_, h.frames.mono fun _ x => (x.page (hp.reshoot _)).pays c⟩
  have k := AlbumLaw.archive c (h.photo_choir hp)
  exact ⟨h.outer, inferInstance, _, k.inStock.lot.mono fun _ x => x.bench⟩

theorem pays [BookLaw] [Price.InitialAPI]
    (hp : p₀.Admitted border) (c : Seal.Mode) :
    (r.bill p₀ c).Pays (tariff (p₀.g.light r.grade)) :=
  (h.fleet hp c).group_pays.back (AlbumLaw.archive c (h.photo_choir hp)).passport

end Turning

/-- A sample representative of the scan. -/
abbrev Take {g : Face} {a : b.Snap} {c}
    (X : (r.finale g a c).C.Obj)
    (y : (Catalog.family V (r.pass g a c)).bup.pre.Obj) :=
  Nonempty ((Catalog.family V (r.pass g a c)).bup.ob y ≅ (r.scan g a c).obj X)

open _root_.Topology in
theorem Turning.wage [BookLaw]
    (h : r.Turning border) (hp : p₀.Admitted border) (c : Seal.Mode)
    {z} (az : p₀.stage.book.shelf.Active z) {s}
    (u : (p₀.stage.book.q z).dir.Eligible s)
    {X : (r.finale p₀.g a c).C.Obj} {y} (t : Take X y) :
    Tendsto (fun j => ((r.shot p₀ j).bounty c).wage z s (y.1 j)) V.f
      (𝓝 ((r.bill p₀ c).wage z s X)) := by
  change Tendsto _ _ (𝓝 (((r.scan p₀.g a c).collect 1 _) X))
  rw [DMap.collect_one]
  exact (h.fleet hp c).wage_tendsto az u t.some

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
