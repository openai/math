module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Vinyl

/-! Upright through the flat frame -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG Pocket Recast Reel Echo Crossfade

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {H : Ac.{0}} [Abel H] [Tensor H] [Measured H] [TensorMeasured H]
    {T : Store.{0}} {W : Stock H T} (e : Echo U W) (r : T.Region)
    {C : DGCat.{0}} [Stable C] {K : BUP U (fun _ => C)}
    {x : Player (unit e.d (zone U r)) C.triCat.ac}
    {D : Ac.{0}} {middle : D} (m : Crossfade x K middle)
    (a : Eyeline x)

local notation "B" => W.C
local notation "R" => world U (world U B)
variable (ces : AF K.cat.triCat.ac (world U (world U W.C)))

/-- The criterion on a flash through the higher-speed charge `ces`,
under any gathering `y`. -/
def Raised (t : AI (a.view.seq e.cast.loc) (m.showtime.acc.seq ces)) : Prop :=
  ∀ y : K.Gather (plan U (world U B)) (fun _ => a.view), ∀ sy : y.get = ces,
    (⟨y,sy.symm ▸ t⟩ : Flash m.showtime e.cast a).Upright

lemma raised (V : AF D R)
    (i : AI (a.view.seq e.cast.loc) (m.enter.play.seq V))
    (j : AI V (m.leave.play.seq ces))
    (k : IsoA (e.cast.loc (e.F a.wire)) (V middle))
    (hi : e.cast.loc.map a.fb.naked.hom ≫ₐ (i.app x.idol).hom ≫ₐ
      V.map m.enter.atSeat.hom = k.hom)
    (d : m.Dressed e.cast a V k) :
    Raised e r m a ces (i.trans (j.pre m.enter.play)) := by
  rintro y rfl
  let t : Flash m.showtime e.cast a := ⟨y,i.trans (j.pre m.enter.play)⟩
  change t.Upright
  let p := (j.app middle).trans (y.get.iso m.leave.atSeat)
  have depart : m.leave.Displays V y.get p := ⟨j,rfl⟩
  let Y := nakedFilm x K m.bulk
  have speed : t.speed.hom = k.hom ≫ₐ p.hom ≫ₐ (y.app Y.pre).hom := by
    change e.cast.loc.map a.fb.naked.hom ≫ₐ
      ((i.app x.idol).hom ≫ₐ (j.app _).hom) ≫ₐ
      y.get.map (m.leave.play.map m.enter.atSeat.hom ≫ₐ m.leave.atSeat.hom) ≫ₐ
        (y.app Y.pre).hom = _
    rw [← hi,y.get.map_seq]
    have hj := j.natural m.enter.atSeat.hom
    rw [AF.seq_map] at hj
    simp only [p,IsoA.trans_hom,AF.iso_hom,Mor.seq_assoc]
    erw [← Mor.seq_assoc (IsoA.hom (j.app _)), ← hj,Mor.seq_assoc]
  intro s
  obtain ⟨g,hg,dress⟩ := d s
  erw [speed, ← Mor.seq_assoc, dress, Mor.seq_assoc, ← Mor.seq_assoc (V.map g),
    depart.hears hg, Mor.seq_assoc, m.dub.gather y Y Y]
  simp only [Mor.seq_assoc]
  rfl




variable (E : AF (world (rerun U) W.C) (world U (world U W.C)))
    (δ : AI (.id _) ((overlay U W.C).seq E))

/-- Comparison from unflattening. -/
def viaFlat : AI (retell U B) ((bounce U B).seq E) where
  app X := δ.app _
  natural {X Y} g := by
    erw [AF.seq_map,← disc_map,δ.natural ((retell U B).map g)]
    rfl

lemma raise (b : T.Bank r) (p : VinylMat U W r middle) (ok : m.Sound (e.socket r) p)
    (V : AF D (world (rerun U) B))
    (i : AI (a.view.seq (bounce U B)) (m.enter.play.seq V))
    (j : AI (V.seq E) (m.leave.play.seq ces))
    (k : IsoA (onDisc e r a) (V middle))
    (hi : (bounce U B).map a.fb.naked.hom ≫ₐ (i.app x.idol).hom ≫ₐ
      V.map m.enter.atSeat.hom = k.hom)
    (hs : ∀ u, (plan (rerun U) B).map (onDisc e r a) (onDisc e r a)
      (fun ij => (spool W.stored r (a.wire.rep ij.1)).play (u ij.1 ij.2)) ≫ₐ k.hom =
        k.hom ≫ₐ V.map (p u)) :
    Raised e r m a ces
      ((((viaFlat E δ).pre a.view).trans (i.post E)).trans (j.pre m.enter.play)) := by
  refine raised e r m a ces _ _ j (((viaFlat E δ).app _).trans (E.iso k)) ?_ ?_
  · change _ ≫ₐ (((viaFlat E δ).app _).hom ≫ₐ E.map (i.app x.idol).hom) ≫ₐ _ = _
    rw [AF.seq_map,IsoA.trans_hom,AF.iso_hom,← hi,E.map_seq,E.map_seq,Mor.seq_assoc]
    have g := (viaFlat E δ).natural a.fb.naked.hom
    rw [AF.seq_map] at g
    erw [← Mor.seq_assoc,g,Mor.seq_assoc]
    rfl
  · intro s
    have surj : Function.Surjective (e.socket r).yearly := e.surj r b _ _
    choose u hu using fun i => surj (s i)
    rw [← funext hu]
    refine ⟨_,ok.exit u,?_⟩
    change _ ≫ₐ (δ.app _).hom ≫ₐ E.map k.hom = ((δ.app _).hom ≫ₐ E.map k.hom) ≫ₐ _
    have g := δ.natural (e.cast.scalar e.d (zone U r) (fun i => (e.socket r).yearly (u i)) a.wire)
    erw [← Mor.seq_assoc,g,Mor.seq_assoc,AF.seq_map,e.stripe,← E.map_seq,
      hs u,E.map_seq,Mor.seq_assoc]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
