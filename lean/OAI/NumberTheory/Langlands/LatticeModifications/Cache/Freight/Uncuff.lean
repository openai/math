module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib.RibTape
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! # Uncuffing is natural -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

variable {v w : Grain M.N} {a b : ∀ i, M.N i}

private theorem entry (i) :
    ((uncuff v a).band.val i).at () ((),()) =
      Ent.ofEq _ _ (((uncuff v a).val i).degree ()) (aid _) := by
  change (((uncuff v a).val i).hom _ _).at () (((uncuff v a).val i).reindex ()) = _
  erw [PktPerm.hom_same, PktPerm.forth]
  simp [uncuff, Rib.val]
  erw [AF.map_aid]

private theorem lift (f : Shoot M (v.wr a) (w.wr b))
    (g : Tape M (v.box.mul (.pure a)) (w.box.mul (.pure b)))
    (e : ∀ i, ((g.val i).at ((),()) ((),())).Like (f.val i)) :
    (uncuff v a).band.seq g = f.tape.seq (uncuff w b).band := by
  apply Tape.ext
  intro i
  apply Mat.ext
  rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
  erw [Tape.seq_val, Tape.seq_val, Mat.seq_at, Mat.seq_at]
  change ∑ _ : Unit × Unit, _ = ∑ _ : Unit, _
  let : Unique (Unit × Unit) := ⟨⟨((),())⟩, fun _ => rfl⟩
  erw [Fintype.sum_unique, Fintype.sum_unique, entry, entry]
  apply Ent.square (Car.like_ofEq ..) (Car.like_ofEq ..) (.refl _) (e i)
  erw [Mor.aid_seq, Active.wr_aid, Mor.seq_aid]
  rfl

/-- In application the shot is `f.spectate a`. -/
theorem uncuff_whisk (f : Shoot M v w) (a) :
    (uncuff v a).band.seq (f.tape.wr (.pure a)) =
      (show Shoot M (v.wr a) (w.wr a) from fun i => (f.val i).whiskR (a i)).tape.seq
        (uncuff w a).band := by
  apply lift
  intro i
  erw [Tape.wr_val, Mat.wr_same]
  exact (Car.Like.refl _).regrade _

theorem uncuff_liftCap (v : Grain M.N) (f : ∀ i, (M.bench i).Arr (a i) (b i)) :
    (uncuff v a).band.seq ((Tape.liftCap M f).wl v.box) =
      (Shoot.fromWire M (v.wr a) (v.wr b) rfl
        (fun i => (M.bench i).A.wl _ (f i))).tape.seq (uncuff v b).band := by
  apply lift
  intro i
  erw [Tape.wl_val, Mat.wl_same]
  simp only [Tape.val, Mat.at, Tape.liftCap, Machine.liftCap, Shoot.val, Shoot.fromWire]
  rw [Ent.wl_ofEq]
  exact (Car.like_ofEq ..).trans (Car.like_ofEq ..).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
