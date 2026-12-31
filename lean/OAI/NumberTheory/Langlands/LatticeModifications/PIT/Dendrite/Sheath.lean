module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite.Bough
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook

/-!
# Absorbing a pulse

Identify the sole entries when a sprig launch is attached
to a seed. The key square is just right unitor vs the
(left) auxiliary whisker in both forms of insertion.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite

open Supply
open scoped Ac

variable {I : Type} {M : Machine I}

private theorem adjust {i} {X Y g h}
    (f : Car (M.R i) (M.bench i).A g X Y) (e : g = h) :
    f.adjust h = f.regrade e := dite_eq_left e

private theorem seqUnique {i : I} {p q r : Pkt (M.N i) Grade}
    (f : Mat (M.R i) (M.bench i).A p q)
    (g : Mat (M.R i) (M.bench i).A q r)
    (j k l) (single : ∀ t, t = k) :
    (f.seq g).at j l = (f.at j k).seq (g.at k l) := by
  rw [Mat.seq_at]
  exact Fintype.sum_eq_single k (fun t n => (n (single t)).elim)

namespace Absorb

variable (a : Grain M.N) (δ : I → Grade) (Y : I → Tokens)

private abbrev trunk : Batch M.N :=
  a.box.mul (fun i => .single ⟨δ i, tUnit _⟩)

private abbrev twig : Batch M.N :=
  .word Y a.aux

private def down : MX M (trunk a δ) (twig a Y) :=
  fun i _ _ _ => (Car.pure _ _ ((M.bench i).F.map (tRUnit (a.aux i)).hom)).adjust _
private def up : MX M (twig a Y) (trunk a δ) :=
  fun i _ _ _ => (Car.pure _ _ ((M.bench i).F.map (tRUnit (a.aux i)).inv)).adjust _

section
variable {a δ Y} {i : I}
  (e : deg (a.w i) + δ i = deg (Y i))

private theorem down_eq (j k l) :
    ((down a δ Y).val i j).at k l = Ent.ofEq _ _ e ((M.bench i).F.map (tRUnit _).hom) :=
  adjust ..

private theorem up_eq (j k l) :
    ((up a δ Y).val i j).at k l = Ent.ofEq _ _ e.symm ((M.bench i).F.map (tRUnit _).inv) :=
  adjust ..
end

private def peel {G : Guard M} {U : UFrame I} (h : G.Good U)
    (k : ∀ᶠ i in U.f, deg (a.w i) + δ i = deg (Y i)) :
    Gird G U (trunk a δ) (twig a Y) where
  hom := down a δ Y
  inv := up a δ Y
  a := by
    filter_upwards [h, k] with i c e j v w
    rw [down_eq e]
    exact (c.right _).1.ofEq _
  b := by
    filter_upwards [h, k] with i c e j v w
    rw [up_eq e]
    exact (c.right _).2.ofEq _
  hom_inv := by
    filter_upwards [k] with i e j
    apply Mat.ext
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    erw [MX.seq_val, seqUnique ((down a δ Y).val i j) _ _ () _ (by rintro ⟨⟩; rfl),
      down_eq e, up_eq e, MX.id_val, Mat.id_same,
      Ent.ofEq_seq, ← AF.map_seq, IsoA.hom_inv, AF.map_aid]
    rfl
  inv_hom := by
    filter_upwards [k] with i e j
    apply Mat.ext
    rintro ⟨⟩ ⟨⟩
    erw [MX.seq_val, seqUnique ((up a δ Y).val i j) _ _ ((), ()) _ (by rintro ⟨⟨⟩, ⟨⟩⟩; rfl),
      up_eq e, down_eq e, MX.id_val, Mat.id_same,
      Ent.ofEq_seq, ← AF.map_seq, IsoA.inv_hom, AF.map_aid]
    rfl

end Absorb

variable {i : I}

private theorem core {Y} (g : EntryCoin M i Y) (E : M.N i)
    {k : Grade} (e : 0 + deg Y = k) (d : deg Y + 0 = k) :
    let f : Car (M.R i) (M.bench i).A (deg Y) (tUnit _) (tUnit _) :=
      Car.mk (g ≫ₐ (M.bench i).F.map (tLUnit _).inv)
    let u := Car.pure (M.R i) (M.bench i).A ((M.bench i).F.map (tRUnit E).hom)
    u.thenTo (seedCar M i g E) e = (f.whiskL E).thenTo u d := by
  have z : k = deg Y := e.symm.trans (zero_add _)
  subst z
  dsimp only
  apply Car.ext
  erw [Car.arr_thenTo, Car.arr_thenTo, Car.act_pure, Car.arr_pure,
    Mor.seq_assoc, Car.eta_act, seedCar, Car.whiskL, Car.arr_mk, Car.arr_mk, Car.arr_mk,
    ← Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq]
  erw [Active.wr_passive, Active.wl_seq, Active.wl_passive, Mor.seq_assoc, Mor.seq_assoc,
    ← AF.map_seq, ← tTriangle, IsoA.inv_hom_seq, ← AF.map_seq,
    ← wl_seq, IsoA.inv_hom, tMap_aid, AF.map_aid, Mor.seq_aid]
  rfl

private theorem whiskCast {X Y} (E) {u v} (e : u = v) (f : Car (M.R i) (M.bench i).A u X Y) :
    (f.regrade e).whiskL E = (f.whiskL E).regrade e := by subst v; rfl

open Absorb

theorem shoots {G : Guard M} {U : UFrame I} (h : G.Good U) (a : Grain M.N)
    (x : Aglet I) (fit : Aglet.Free U a.ag x)
    (g : Coins M x.w)
    (f : Shoot M a (a.plus x)) (same : f.Same U (sow g a (a.ag+x))) :
    Redress G U ((Pulse.shot (Y := x.w) (fun i _ => g i)).wl a.box) f.mx := by
  have align : ∀ᶠ i in U.f,
      deg (a.w i) + deg (x.w i) = deg ((a.plus x).w i) :=
    fit.mono fun _ d => (deg_union d).symm
  refine ⟨peel a (fun _ => 0) a.w h (.of_forall fun _ => add_zero _),
    peel a _ _ h align, ?_⟩
  change ((down a (fun _ => 0) a.w).seq f.mx).Same U
    (MX.seq _ (down a (fun i => deg (x.w i)) (a.plus x).w))
  filter_upwards [align, same] with i d e j
  apply Mat.ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
  have eq : (f.mx.val i j).at () () = (seedCar M i (g i) (a.aux i)).regrade (by
      change deg (x.w i) = deg ((a.plus x).w i) - deg (a.w i)
      rw [← d, add_sub_cancel_left]) := e.trans (adjust ..)
  erw [MX.seq_val, MX.seq_val, MX.wl_val,
    seqUnique _ (f.mx.val i j) _ () _ (by rintro ⟨⟩; rfl),
    seqUnique _ ((down a (fun i => deg (x.w i)) (a.plus x).w).val i j) _ ((), ()) _
      (by rintro ⟨⟨⟩, ⟨⟩⟩; rfl),
    Mat.wl_same,
    down_eq (a:=a) (δ:=fun _ => 0) (Y:=a.w) (i:=i) (add_zero _), down_eq d, eq]
  have p : ((Pulse.shot (Y := x.w) (fun i _ => g i)).val i j).at () () =
      (Pulse.car (fun i _ => g i) i j).regrade (sub_zero _).symm := rfl
  erw [p, Ent.seq, Ent.seq, Ent.ofEq, Ent.ofEq, Ent.wl, whiskCast, Car.regrade_regrade,
    Car.regrade_thenTo, Car.regrade_thenTo, Car.thenTo_regrade, Car.thenTo_regrade]
  exact core (g i) (a.aux i) _ _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite
