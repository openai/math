module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.TensorIsomorphisms
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SingletonMix
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss

/-!
Spinner

Across an exposed primitive fee in the lamp, the covered and
tight cut compares to the whole passive insertion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac Topology
open Supply Filter

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {m : I → Marker}

namespace Ble

variable {X Y : ∀ i, (p i).C} {u v w : ∀ i, Sb (X i)}

theorem tiny_of {d : I → ℝ} (a : Tendsto d s.U.f (𝓝 0))
    (h : ∀ᶠ i in s.U.f, (p i).gap (u i) (v i) / s.unit m i ≤ d i) :
    Ble s p m u v :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (.of_forall fun i => div_nonneg ((p i).gap_nonneg ..) ((s.s i).unit_pos _).le) h

theorem routed (a : Ble s p m u v) (b : Ble s p m v w) : Ble s p m u w := by
  have e := Tendsto.add a b
  rw [zero_add] at e
  apply tiny_of e
  refine .of_forall fun i => ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((p i).gap_triangle ..) ((s.s i).unit_pos _).le

theorem along_push (a : Ble s p m u v) (f : ∀ i, Mor (X i) (Y i)) :
    Ble s p m (fun i => (f i).push (u i)) (fun i => (f i).push (v i)) :=
  tiny_of a (.of_forall fun i => div_le_div_of_nonneg_right
    ((p i).gap_push ..) ((s.s i).unit_pos _).le)

end Ble

section Year
variable {B : Bench} {X Y U V : B.N}

private theorem poke_aux
    (m : Mor (U ⊗ₒ V) U) (e : Mor (tUnit B.N) V)
    (h : U ◁ₐ e ≫ₐ m = (tRUnit _).hom) (f : B.Arr X Y) :
    Payload.act B.A (f ≫ₐ B.F.map ((tLUnit Y).inv ≫ₐ e ▷ₐ Y)) m = B.A.wl U f := by
  rw [Payload.act,B.A.wl_seq, B.A.wl_passive,Mor.seq_assoc,← B.F.map_seq,
    wl_seq,Mor.seq_assoc,← Mor.seq_assoc (U ◁ₐ (e ▷ₐ Y)), tAssoc_inv_nat,
    Mor.seq_assoc,← wr_seq,h,← tTriangle,IsoA.inv_hom_seq,
    ← wl_seq,IsoA.inv_hom,tMap_aid,B.F.map_aid,Mor.seq_aid]

theorem pocket_absolute {l : Lamp B} (h : l.Good) (S : l.Cut X) (f : Coin B Y) :
    (l.eye.map (B.A.wl X f)).push (l.wr S (tUnit B.N)) =
      (l.eye.map (pocket X f)).push S := by
  rw [pocket,l.eye.map_seq,Mor.seq_push,← h.bright.wr_unit S]
  rw [← Mor.seq_push _ (l.eye.map (B.F.map _))]
  erw [← l.eval.map_seq,IsoA.hom_inv,l.eval.map_aid,Mor.aid_push,h.bright.wr_unit]

theorem redeem_pocket {f : Coin B Y} {r : ReturnCoin B Y} (e : r ≫ₐ f = aid _) :
    redeem X r ≫ₐ pocket X f = aid _ := by
  rw [redeem,pocket,Mor.seq_assoc,← Mor.seq_assoc (B.F.map ..), ← B.F.map_seq,
    IsoA.hom_inv,B.F.map_aid,Mor.aid_seq,← B.A.wl_seq,e,B.A.wl_aid]

end Year

variable {A : I → Tokens} {x : Qty} {P : Plate p} {r t : ∀ i, Slip M i}

namespace Tight
open Spin
variable (h : Tight s x x P P) (full : ∀ i, (p i).Full)
    (a : Mark s x A m) (l : RoleSpare s.U A)
    {X Y : Battery M}

include h full a l

theorem arm
    (lX : FitsBattery s X) (lY : FitsBattery s Y)
    (f : ∀ i, (M.bench i).Arr (X i) (Y i))
    (ur : Auth s A r) (ut : Auth s A t) :
    Ble s p m
      (fun i => ((p i).eye.map ((M.bench i).A.wl (M.V i (A i)) (f i))).push
        (P.signedWr i (A i) (r i) (X i)))
      (fun i => P.signedWr i (A i) (t i) (Y i)) := by
  apply Ble.tiny_of <| h.payload full a a l l (D := fun _ => ∅)
    (.of_forall fun _ => by rw [deg_empty,add_zero]) lX lY
    (fun i => f i ≫ₐ (M.bench i).F.map ((tLUnit _).inv ≫ₐ (M.book i).unit ▷ₐ _)) ur ut
  refine .of_forall fun i => ?_
  dsimp only
  erw [poke_aux _ _ (M.runit ..).2.2]
  exact le_rfl

omit h full a l in
private theorem unitFits (M : Machine I) (s : Station I) :
    FitsBattery s (fun i => tUnit (M.N i)) :=
  ⟨1, .of_forall fun _ => (Bench.rank_unit _).le⟩

theorem yields
    (lY : FitsBattery s Y)
    (f : ∀ i, Coin (M.bench i) (Y i))
    (ur : Auth s A r) (ut : Auth s A t) :
    Ble s p m
      (fun i => ((p i).eye.map (pocket (M.V i (A i)) (f i))).push
        (P.signed i (A i) (r i)))
      (fun i => P.signedWr i (A i) (t i) (Y i)) := by
  apply Ble.tiny_of <| h.arm full a l (unitFits ..) lY f ur ut
  refine .of_forall fun i => ?_
  erw [← pocket_absolute (full i).toGood]; exact le_rfl

theorem returns
    (lX : FitsBattery s X)
    (f : ∀ i, ReturnCoin (M.bench i) (X i))
    (ur : Auth s A r) (ut : Auth s A t) :
    Ble s p m
      (fun i => ((p i).eye.map (redeem (M.V i (A i)) (f i))).push
        (P.signedWr i (A i) (r i) (X i)))
      (fun i => P.signed i (A i) (t i)) := by
  apply Ble.tiny_of <| (h.arm full a l lX (unitFits ..) f ur ut).along_push
    (fun i => (p i).eval.map (tRUnit _).hom)
  refine .of_forall fun i => ?_
  dsimp only [Plate.signedWr]
  erw [(full i).bright.wr_unit,
    redeem,(p i).eye.map_seq,Mor.seq_push]
  exact le_rfl

end Tight

namespace Spin

def ClearArrow (s : Station I) (p : Lamps M) (m : I → Marker)
    {X Y : ∀ i, (p i).C} (f : ∀ i, Mor (X i) (Y i)) :=
  Small s p m (fun i => (f i).ker.obj) ∧ Small s p m (fun i => (f i).range.quot)

theorem clear_eye {X Y : Battery M} (f : ∀ i, (M.bench i).Arr (X i) (Y i)) :
    ClearArrow s p m (fun i => (p i).eye.map (f i)) ↔
      Tendsto (fun i => (p i).damage (f i) / s.unit m i) s.U.f (𝓝 0) := by
  constructor
  · rintro ⟨a,b⟩
    rw [← zero_add (0 : ℝ)]
    exact (Tendsto.add a b).congr fun _ => (add_div ..).symm
  · intro h
    have small {Z : ∀ i, (p i).C}
        (z : ∀ i, (p i).ν (Z i) ≤ (p i).damage (f i)) : Small s p m Z :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun i => div_nonneg ((p i).ν_nonneg _) ((s.s i).unit_pos _).le)
        (fun i => div_le_div_of_nonneg_right (z i) ((s.s i).unit_pos _).le)
    exact ⟨small (fun _ => Lamp.ker_le_damage ..),small fun _ => Lamp.coker_le_damage ..⟩

structure Shifts (s : Station I) (p : Lamps M) (m : I → Marker)
    {X Y : ∀ i, (p i).C} (f : ∀ i, Mor (X i) (Y i))
    (u : ∀ i, Sb (X i)) (v : ∀ i, Sb (Y i)) : Prop where
  clear : ClearArrow s p m f
  sends : Ble s p m (fun i => (f i).push (u i)) v
  fills : Ble s p m v (fun i => (f i).push (u i))

private theorem reflect_aux
    {X Y U V : ∀ i, (p i).C}
    (f : ∀ i, Mor (X i) (U i)) (g : ∀ i, Mor (V i) (Y i))
    (q : ∀ i, Mor (X i) (Y i)) (k : ∀ i, Mor (U i) (V i))
    {c : ∀ i, Sb (X i)} {d : ∀ i, Sb (Y i)} {e : ∀ i, Sb (U i)} {r : ∀ i, Sb (V i)}
    (l : ∀ᶠ i in s.U.f, q i = f i ≫ₐ k i ≫ₐ g i ∧ (g i).Monic)
    (a : Ble s p m d (fun i => (q i).push (c i)))
    (b : Ble s p m (fun i => (f i).push (c i)) e)
    (h : Ble s p m (fun i => (g i).push (r i)) d) :
    Ble s p m r (fun i => (k i).push (e i)) := by
  have t : Ble s p m (fun i => (q i).push (c i))
      (fun i => (g i).push ((k i).push (e i))) := by
    apply Ble.tiny_of (b.along_push fun i => k i ≫ₐ g i)
    filter_upwards [l] with i m
    rw [m.1]
    simp only [Mor.seq_push]
    exact le_rfl
  apply Ble.tiny_of (h.routed (a.routed t))
  filter_upwards [l] with i m
  rw [← (p i).gap_push_monic m.2]
  exact le_rfl

theorem exposedShift
    (h : Tight s x x P P)
    (full : ∀ i, (p i).Full)
    {D} {g : Coins M D}
    (vc : Vacant s p g) (cover : Covered s x P g)
    {X Y : Battery M}
    (f : ∀ i, Mor (X i) (M.V i (D i) ⊗ₒ Y i))
    (ex : ∀ᶠ i in s.U.f, Exposes (g i) (f i))
    (a : Mark s x A m) (b : Mark s x (fun i => A i ∪ D i) m)
    (l : RoleSpare s.U A) (k : RoleSpare s.U (fun i => A i ∪ D i))
    (fits : Fits s A m D)
    (ur : Auth s A r) (ut : Auth s (fun i => A i ∪ D i) t) :
    Shifts s p m
      (fun i => (p i).eval.map
        (Insert.one ((M.book i).mul (A i) (D i) (A i ∪ D i)) (f i)))
      (fun i => P.signedWr i (A i) (r i) (X i))
      (fun i => P.signedWr i (A i ∪ D i) (t i) (Y i)) := by
  simp only [Exposes] at ex
  obtain ⟨u,ex⟩ := s.U.eventually_exists.mp ex
  obtain ⟨v,ex⟩ := s.U.eventually_exists.mp ex
  have xx : FitsBattery s X :=
    ⟨1,ex.mono fun i w => le_of_eq
      (((M.bench i).rank_eq w.2.1.iso).symm.trans (Bench.rank_unit _))⟩
  have yy : FitsBattery s Y :=
    ⟨1,ex.mono fun i w => le_of_eq
      (((M.bench i).rank_eq w.2.2.iso).trans (Bench.rank_unit _))⟩
  constructor
  · have c := (clear_eye (fun i => put M i (A i) (D i) (A i ∪ D i) (g i))).mp
      (vc.kick_mark a fits)
    apply (clear_eye fun i => (M.bench i).F.map _).mpr
    apply c.congr'
    filter_upwards [ex] with i w
    rw [w.1, put_cash, (full i).damage_iso_seq (pocket_iso _ w.2.1),
      (full i).damage_seq_iso _ (redeem_iso _ w.2.2)]
  · apply Ble.tiny_of (h.payload full a b l k
      (fits.disj.mono fun _ e => (deg_union e).symm) xx yy
      (fun i => (M.bench i).F.map (f i)) ur ut)
    refine .of_forall fun i => ?_
    dsimp only
    rw [Payload.act, Active.wl_passive, ← AF.map_seq]
    exact le_rfl
  · refine reflect_aux _ _ _ _ ?_ (cover A m a l fits r t ur ut)
      (h.yields full a l xx u ur ur) (h.returns full b k yy v ut ut)
    filter_upwards [ex] with i w
    rw [w.1, put_cash,(p i).eye.map_seq,(p i).eye.map_seq]
    exact ⟨rfl,((p i).eye.view.map_isIso (redeem_iso _ w.2.2)).monic⟩

end Spin

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
