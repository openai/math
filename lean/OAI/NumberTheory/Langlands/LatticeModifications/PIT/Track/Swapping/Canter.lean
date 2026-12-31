module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.Swapping.Camel
public import OAI.NumberTheory.Langlands.LatticeModifications.Lapel

import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
Travel tape and singleton seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track.Swapping

open Supply Sack Cube Tariff Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {x : Qty} {T A B X Y Z : I → Tokens} {m n : I → Marker} {E : Battery M}

open Spin

variable {i : I}

def canter (f : Op Y E) (X Z : I → Tokens) : Tape M (.word X E) (.word Z E) := by
  classical
  exact fun i _ _ =>
    if e : deg (Y i) = deg (Z i) - deg (X i) then
      (Car.mk (f.val i ≫ₐ (M.bench i).F.map (tBraid ..).hom)).regrade e
    else 0

def ride (a : Sack M) (f : Op Y E) (X Z : I → Tokens) :
    Tape M (pack a X E) (pack a Z E) :=
  fun i => ((canter f X Z).val i).wl (a.box i)

abbrev Touch (A X : I → Tokens) (i : I) :=
  deg (A i) + deg (X i) = deg (addenda A X i)

variable (s) in
def chart (m : I → Marker) (E : Battery M) (e : Touch A X i) :
    Dial M i (pack (camel M s A m) X E i)
      (fun _ : Unit => addenda A X i) (fun _ => E i ⊗ₒ reserve M s m i) where
  idx := ⟨fun _ => ((),()),fun _ => (),fun _ => rfl,fun _ => rfl⟩
  pos _ := (Posture.refl _).pin _ e

theorem rideWrites (f : Op Y E) (e : Touch A X i) (d : Touch A Z i)
    (k : deg (X i) + deg (Y i) = deg (Z i)) :
    (chart s m E e).Writes (chart s m E d) (D := fun _ => Y i)
      (fun _ => Payload.wr (M.bench i).A (f.val i) (reserve M s m i))
      ((ride (camel M s A m) f X Z).val i) where
  diag _ := by
    dsimp only [ride,Tape.val,chart,Equiv.coe_fn_mk]
    rw [Mat.wl_same]
    have eq : deg (Y i) = deg (Z i) - deg (X i) := eq_sub_of_add_eq' k
    apply Posture.Writes.pin
    apply Posture.writes_refl eq
    simp only [canter, Mat.at, dite_eq_left eq]
    rfl
  off h := (h (Subsingleton.elim ..)).elim

theorem rideArrow (w : (p i).eye.Power) (f : Op Y E) (e : Touch A X i) (d : Touch A Z i)
    (k : deg (X i) + deg (Y i) = deg (Z i)) :
    ((chart s m E e).lapel w).Arrow ((chart s m E d).lapel w)
      (fun _ => blade p f (addenda A X) (addenda A Z) i)
      ((ride (camel M s A m) f X Z).map p i) :=
  (rideWrites f e d k).lapel (f := fun _ => f.val i) w

theorem touch {P : Plate p} (a : Steppe s x T A m) (v : Inv s x T P X) :
    ∀ᶠ i in s.U.f, Touch A X i := by
  obtain ⟨_,j,_⟩ := v.ok
  exact (a.fits_plus j).disj.mono fun _ h => (deg_union h).symm

abbrev Rolls (a : Sack M) (E : Battery M) (X : I → Tokens) :=
  Receipts M (pack a X E)

abbrev copy {a : Sack M} (r : ∀ i, Slip M i) : Rolls a E X := fun i _ => r i

theorem copies (e : ∀ᶠ i in s.U.f, Touch A X i) {r : ∀ i, Slip M i}
    (h : Auth s (addenda A X) r) :
    Receipts.Valid s.U (copy r : Rolls (camel M s A m) E X) := by
  filter_upwards [e,h] with i e h j
  have wd := (chart s m E e).wd ()
  exact wd.symm ▸ h

theorem copy_cut (w : (p i).eye.Power) (g : (p i).Bright) (P : Plate p)
    (e : Touch A X i) (r : ∀ i, Slip M i) :
    ((chart s m E e).lapel w).Cut (fun _ => payNote P E (addenda A X) r i)
      (P.claim (copy r : Rolls (camel M s A m) E X) i) :=
  (chart s m E e).lapel_cut w g P (fun _ => r i)

end Track.Swapping

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
