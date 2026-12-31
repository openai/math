module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dock
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Fly
import OAI.NumberTheory.Langlands.Price.Regular

/-!
# Oscillators in constant completions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Filter BUP DSeries

private abbrev U := UFrame.omega

variable {X Y : DGCat.{0}} [Stable X] [Stable Y] [BUP.Law]

private abbrev cst (p : Price X.triCat) : Prices (fun _ : ℕ => X) := fun _ => p
private abbrev large (p : Price X.triCat) := BUP.now U _ (cst p)
omit [BUP.Law] in
private theorem yard (p : Price X.triCat) : (large p).MatchesNow (cst p) :=
  BUP.matches_now ..

private def harbor (p : Price X.triCat) : Dock p where
  E := (large p).cat
  q := ⟨(yard p).fare,(yard p).complete⟩
  i := (large p).diagonal


private theorem harbor_valid (p : Price X.triCat) : (harbor p).Valid where
  mass x := by
    let y : (large p).pre.Obj := ⟨fun _ => x,(stamp_always U p x).bulk⟩
    have s : (always U p).Stamp (yard p).fare (fun _ => x) ((large p).diagonal.obj x) :=
      ((yard p).stamp y).of_iso ((yard p).exec_diagonal.obj x y (fun _ => ⟨DMap.objId X x⟩)).some.symm
    exact s.mass.symm.trans (stamp_always U p x).mass
  disp c := DMap.shows_one.mp ((yard p).diagonal_shows c.regular)

private theorem harbor_sq {p : Price X.triCat} {q : Price Y.triCat} {f : X ⟶ Y}
    {g : (large p).cat ⟶ (large q).cat}
    (v : (large p).Via (large q) id (fun _ => f) g) :
    (harbor p).i ≫ g = f ≫ (harbor q).i := by
  have a := v.after (yard p).exec_diagonal
  have b := (yard q).exec_diagonal.pre f
  simp only [Category.comp_id, Category.id_comp] at a b
  exact a.unique b


theorem docks : Docks := by
  constructor
  intro _ _ p
  refine ⟨harbor p, harbor_valid _, ?_, ?_⟩
  · intro _ _ q f disp
    have times : (series U (cst p)).Times (series U (cst q)) (fun _ => f) 1 :=
      times_of_shows_const (Eventually.of_forall fun _ => DMap.shows_one.mpr disp)
    have v := (yard p).via_times (yard q) tendsto_id times
    exact ⟨harbor q,harbor_valid _,_,harbor_sq v,
      DMap.shows_one.mp (v.shows (yard p) (yard q) tendsto_id times)⟩
  · intro _ _ q f η s
    have moves :=
      moves_of_spin (U := U) (P := cst p) (Q := cst q) (f := fun _ => f)
        (Eventually.of_forall fun _ => s)
    have v := (yard p).via_moves (yard q) tendsto_id moves
    exact ⟨harbor q,harbor_valid _,_,harbor_sq v,
      fly (Eventually.of_forall fun _ => s) (v.gives (yard p) (yard q) tendsto_id moves)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
