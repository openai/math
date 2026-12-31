module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Semaphore.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SunPulse
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TariffJar
import OAI.NumberTheory.Langlands.LatticeModifications.Lapel
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
Annual singleton shot test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Semaphore

open Supply Tariff Filter
open scoped Ac

variable {I : Type} {M : Machine I} {Y : I → Tokens}
    (f : Pulse M Y) (v : Viewer M)

private def ds (A : I → Tokens) (i) :
    Dial M i (((.text M A : Batch M.N).mul (.unit _)) i)
      (fun _ : Unit => A i) (fun _ => tUnit _) where
  idx := (Equiv.punitProd _).symm
  pos _ := (Posture.refl _).baste (add_zero _)

private def dt (A : I → Tokens) {i} (e : Disjoint (A i) (Y i)) :
    Dial M i (((.text M A : Batch M.N).mul (.text M Y)) i)
      (fun _ : Unit => A i ∪ Y i) (fun _ => tUnit _) where
  idx := (Equiv.punitProd _).symm
  pos _ := (Posture.refl _).baste (deg_union e).symm

private theorem cord (A : I → Tokens) {i} (e : Disjoint (A i) (Y i)) :
    ((ds A i).cord (v.lamp i)).incl () ≫ₐ v.map ((Pulse.shot f).wl (.text M A)) i ≫ₐ
      ((dt A e).cord (v.lamp i)).proj () =
    (v.lamp i).eye.active.wr (beam v.lamp (Pulse.coin f v) A i) (tUnit _) := by
  let q := ray (Pulse.coin f v)
  let g := (Pulse.shot f).val i (v.mask i)
  have h : (Posture.refl _).Writes (Posture.refl _) (h := deg (Y i)) (q.val i)
      (g.at () ()) :=
    Posture.writes_refl (sub_zero _).symm
      (congrArg (fun z => Car.regrade z (sub_zero _).symm) (ray_car f v i).symm)
  have r := (h.baste (add_zero (deg (A i))) (deg_union e).symm).read
  unfold Viewer.map MX.glow MX.fire beam
  rw [Dial.cord_cell,← ray_spin,Op.spin]
  apply congrArg
  unfold Dial.entry Op.act
  rw [M.mul_grade i (deg_union e).symm]
  erw [Mat.wl_same g (Batch.text M A i) () () ()]
  exact r

variable {A : I → Tokens} {s : Station I} {m : I → Marker}

theorem shot_pay (w : ∀ i, (v.lamp i).Full)
    (P Q : Plate v.lamp) (d : ∀ᶠ i in s.U.f, Disjoint (A i) (Y i))
    (h : ∀ {r t}, Auth s A r → Auth s (addenda A Y) t →
      Ble s v.lamp m (fun i => (beam v.lamp (Pulse.coin f v) A i).push (note P A r i))
        (note Q (addenda A Y) t))
    (r t) (u : Receipts.Valid s.U r) (z : Receipts.Valid s.U t) :
    Ble s v.lamp m
      (fun i => (v.map ((Pulse.shot f).wl (.text M A)) i).push (P.claim r i)) (Q.claim t) := by
  have e : Auth s A (fun i => r i ((),())) := by
    filter_upwards [u] with i hr
    have p := hr ((ds A i).idx ())
    rw [(ds A i).wd] at p
    exact p
  have e' : Auth s (addenda A Y) (fun i => t i ((),())) := by
    filter_upwards [z,d] with i ht hd
    have p := ht ((dt A hd).idx ())
    rw [(dt A hd).wd] at p
    exact p
  refine Ble.tiny_of (h e e') ?_
  filter_upwards [d] with i hd
  apply div_le_div_of_nonneg_right _ (s.unit_pos m i).le
  unfold Plate.claim
  rw [← (ds A i).cord_cut (w i).bright,← (dt A hd).cord_cut (w i).bright]
  refine (Lamp.gap_head_tail _ _ _
    ((v.lamp i).wr (P.signed i (A i) (r i ((),()))) (tUnit _)) _ _).trans ?_
  rw [Fintype.sum_unique]
  erw [cord f v,← (w i).bright.wr_push,(w i).toGood.tariff,Bench.rank_unit,mul_one]
  exact le_rfl

end Semaphore

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
