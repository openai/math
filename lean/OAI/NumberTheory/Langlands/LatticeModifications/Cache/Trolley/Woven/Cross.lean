module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Drape
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Bend
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick.Posted

/-! # Crossings from hot cloth data -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
open DG _root_.CategoryTheory Emission Supply Drape

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F G : Face} {m : S.Records} {h : Perch x U F G m}
variable {I' : Type} {S' : Theme I'} {x' : Years K S'} {U' : UFrame I'}
    {F' G' : Face} {m' : S'.Records} {h' : Perch x' U' F' G' m'}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable [RoofLaw]

structure Woven (t : Trolley h M) : Prop where
  sewn : t.Sewn
  realizes : t.Safe → t.Realizes t.rack

variable {t : Trolley h M} {t' : Trolley h' M}
variable {X : h.X ⟶ h'.X} {Z : DGCat.{0}} [Stable Z] {Q : Price Z.triCat} {s : Scanner Z}
variable {d : Unit → ℕ}

attribute [local irreducible] DGCat.instCategoryObj DGCat.Obj.h Nick.post Nick.pre

omit [Stable Z] in
lemma Woven.postS (w : Woven t) (safe : t.Safe)
    {σ} (p : h.tX.Pencil d σ) (R : h.Y ⟶ Z) :
    ((t.SPlane p).post R.h).Equal
      (((t.rack.SOn p.arm).post (R.rep.post _)).sheet h.posGen (Probe.panel ℚ d Z)) := by

  rw [sheet_panel_post]
  exact (w.sewn.planeS safe p).post _

omit [Stable Z] in
lemma Woven.postT (w : Woven t) (safe : t.Safe)
    {q} (hot : t.HotY q) (R : h.X ⟶ Z) :
    ((t.TPlane q).post R.h).Equal
      (((t.rack.T q).post R.rep).sheet h.posGen (point Z)) := by
  rw [sheet_point_post]
  exact (w.sewn.planeT safe _ hot).post _

lemma Woven.boundedS (w : Woven t) (safe : t.Safe)
    {σ} (p : h.tX.Pencil d σ) {R : h.Y ⟶ Z} {z y}
    (hz : z ∈ F.cone.tube) (hy : y ∈ G.cone.tube)
    (bd : (h.vY.P.price y).MapBounded Q R.h) :
    LineBound (h.vX.P.price z) Q ((t.rack.SOn p.arm).post (R.rep.post _)) :=
  line_hook p (a := t.rack.S)
    (fun a => (w.realizes safe).boundedS hz hy (h.tX.gen.obj a)) bd


lemma Woven.crossS (w : Woven t) (w' : Woven t') (safe' : t'.Safe)
    {σ} (p : h.tX.Pencil d σ) {σ'} (p' : h'.tX.Pencil d σ')
    (o : σ.origin = 0) (pos : ∀ c, 0 < σ.dir () c)
    (k : Core h.hedgeX.grove h.posGen h'.posGen X.h)
    {L : h.Y ⟶ Z} {R : h'.Y ⟶ Z}
    {z z' y y'} (hz : z ∈ F.cone.tube) (hz' : z' ∈ F'.cone.tube)
    (hy : y ∈ G.cone.tube) (hy' : y' ∈ G'.cone.tube)
    (c : Q.DirectComplete)
    (bd : (h.vX.P.price z).MapBounded (h'.vX.P.price z') X.h)
    (left : (h.vY.P.price y).Display Q L.h)
    (right : (h'.vY.P.price y').MapBounded Q R.h)
    (good : s.Good)
    (fat : ((t.SPlane p).post L.h).Fat t.Ω s (lineHigh d))
    (spread : Spreads h.hedgeX.grove h.posGen ((t.SPlane p).post L.h) (lineHigh d))
    (lace : Nonempty (Lace k.bend (((t.SPlane p).post L.h).pre k.map)
      ((t'.SPlane p').post R.h) (lineHigh d))) :
    t.Safe ∧ (t.rack.SOn p.arm).Posted (t'.rack.SOn p'.arm) X (L.diag _) (R.diag _) := by
  have : ∀ x, ((Probe.panel ℚ d Z).obj x).Additive :=
    fun x => inferInstanceAs (dot Z d x.level).h.Additive

  obtain ⟨patch⟩ := spread.match (F := X.rep) k lace.some (w'.postS safe' p' R)
  have eq (A : DGCat.{0}) (f : A ⟶ Z) :
      f.diag (Probe.shape ℚ d) = DMap.mk (f.rep.post _) := by rw [← DMap.diag_mk, f.mk_rep]
  rw [Nick.posted_iff (eq _ L) (eq _ R)]
  exact w.sewn.tieS p o pos L _ hz hy c left
    ((w'.boundedS safe' p' hz' hy' right).pre (F := X.rep) bd) good fat patch


lemma Woven.crossT (w : Woven t) (w' : Woven t') (safe : t.Safe) (safe' : t'.Safe)
    {q q'} (hot : t.HotY q) (hot' : t'.HotY q')
    (k : Core h.hedgeX.grove h.posGen h'.posGen X.h)
    {L : h.X ⟶ Z} {R : h'.X ⟶ Z}
    {z z' y y'} (hz : z ∈ F.cone.tube) (hz' : z' ∈ F'.cone.tube)
    (hy : y ∈ F.cone.tube) (hy' : y' ∈ F'.cone.tube)
    (c : Q.DirectComplete)
    (bd : (h.vX.P.price z).MapBounded (h'.vX.P.price z') X.h)
    (left : (h.vX.P.price y).Display Q L.h)
    (right : (h'.vX.P.price y').MapBounded Q R.h)
    (good : s.Good)
    (fat : ((t.TPlane q).post L.h).Fat t.Ω s pointHigh)
    (lace : Nonempty (Lace k.bend (((t.TPlane q).post L.h).pre k.map)
      ((t'.TPlane q').post R.h) pointHigh)) :
    (t.rack.T q).Posted (t'.rack.T q') X L R := by
  have : ∀ x, ((point Z).obj x).Additive := fun _ => inferInstanceAs (𝟭 Z.Obj).Additive
  obtain ⟨patch⟩ := k.match (F := X.rep) lace.some
    (w.postT safe hot L) (w'.postT safe' hot' R)
  exact w.sewn.tieT safe q hot L _ hz hy c left
    ((Bound.post ((w'.realizes safe').boundedT hz' hy' q' hot') (F := R.rep) right).pre
      (F := X.rep) bd) good fat patch

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
