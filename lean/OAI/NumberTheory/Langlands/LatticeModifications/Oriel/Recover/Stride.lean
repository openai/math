module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Recover
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.License.Cross
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Exchange
import OAI.NumberTheory.Langlands.LatticeModifications.Sale
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Stepping with a recovery arrow
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel
open _root_.CategoryTheory DG Emission

set_option backward.isDefEq.lazyProjDelta false

open Lab

variable [BookLaw] [Price.InitialAPI] [SealLaw]
variable {ι κ : Type} {L : Lab ι} {P : Lab κ} {p : Route ι κ}
  {A B : Scene L} {m : Seal.Mode}
  {V W : Venue P} {y : A.seed.Rep V.C.Obj} {y' : B.seed.Rep W.C.Obj}
  {G G' : Graph} {a : G.Map A.seed} {b : G'.Map B.seed}
  {S : Signal G G'}
  {F : (A.sec m).C ⟶ (B.sec m).C} {J : V.C ⟶ W.C} {r s : ℝ}

/-- Transfer recovery of a record arrow along the two compatible carries. -/
theorem Recover.step (ready : A.Ready) (dense : A.Dense m a)
    (v : V.License L p) (w : W.License L p) (sold : B.SoldAt m W p y' 1)
    (run : A.Runs m (B.sec m).P.price r F)
    (showJ : ∀ ⦃z⦄, z ∈ P.tube → J.Shows (V.P.price z) (W.P.price z) s)
    (full : S.Full)
    (sf : S.Carry (((A.gen m).pre a).post F.h) ((B.gen m).pre b))
    (sj : S.Carry ((y.pre a).post J.h) (y'.pre b))
    {u : G.Obj}
    {X : (A.sec m).C.Obj} {f : X ⟶ (A.gen m).obj (a.obj u)}
    {Y : V.C.Obj} {g : Y ⟶ y.obj (a.obj u)}
    {Z : W.C.Obj} {g' : Z ⟶ y'.obj (b.obj (S.v u))}
    (hj : Same (J.h.map g ≫ (sj.iso u).hom) g')
    (recover : Recover A m V p y (a.obj u) g f) :
    Recover B m W p y' (b.obj (S.v u)) g' (F.h.map f ≫ (sf.iso u).hom) := by
  obtain ⟨M, hM, i, hi⟩ := recover
  obtain ⟨N, hN⟩ := sold
  obtain ⟨j⟩ := hN.gen
  obtain ⟨H, hH, square⟩ := v.cross w showJ
  let k : (V.delay L p).h ⋙ H.h ≅ J.h ⋙ (W.delay L p).h :=
    (DMap.hComp _ _).symm ≪≫ eqToIso (congrArg DMap.h square) ≪≫ DMap.hComp _ _
  have exts : Across.Extends ((A.gen m).pre a) (F.h ⋙ N.h) (M.h ⋙ H.h) :=
    Across.post
      (dense.iso_small ready (w.seats m)
        (fun _ hz => (run hz).trans (hN.shows hz))
        (fun _ hz => (hM.shows hz).trans (hH hz)))
      (DMap.hComp _ _) (DMap.hComp _ _)
  exact ⟨N, hN, j, exchange full k exts sf sj
    (Graph.Rep.isoPre i a) (Graph.Rep.isoPre j b) hi hj⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
