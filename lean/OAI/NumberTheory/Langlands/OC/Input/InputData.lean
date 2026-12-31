module

public import OAI.NumberTheory.Langlands.OC.Input.Host
public import OAI.NumberTheory.Langlands.OC.Stages
import OAI.NumberTheory.Langlands.OC.Input.ShareLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Ordinary realizations over a single field from integral graphs

`Input.data_good` gives explicit single-field data.

The stronger agreement is there on the nose: on Syntax we can use
`Host.pure`, on which the read map agrees with the original
on integral matrices (`agree`, `Host.read_pure`). Iso
from any other presentation (e.g. the one used in `data`) is
reading the identity (`Host.iso`), intertwining by `Host.seq`.
So these data really extend.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Input

open Arith

variable {s : Scale} {F : LField} {R : Arith} (d : Input s F R)
variable [AdeleBoxBound] [R.NeutralTensor]

def seat (X : Space s) := (d.exists_host X).choose

def host : (A : Wire s) → d.Host A.space (A.bundle d.seat) :=
  Wire.decorate _ d.Host (.pure d .unit) (fun x y ↦ x.pair y)
    (fun X ↦ (d.exists_host X).choose_spec.2.some)

def fill {T : LField → Type*} (empty : ∀ E, T E) (x : T F) (E) : T E := by
  classical
  exact if h : F = E then h ▸ x else empty E

omit [AdeleBoxBound] in
private lemma fill_eq {T : LField → Type*} (empty : ∀ E, T E) (x : T F) :
    fill empty x F = x := by rw [fill, dite_eq_left rfl]

def data : Data s R where
  atom := d.seat
  map {E} A B := fill (T := fun G ↦ Mat A.space B.space G →
    Mor (A.bundle d.seat).gen (B.bundle d.seat).gen) (fun _ _ ↦ 0)
    ((d.host A).read (d.host B)) E
  twist {E} := fill (T := fun G ↦ Divisor s G → R.Twist) (fun _ _ ↦ 0) d.share E

lemma data_map (A B) : d.data.map (F := F) A B = (d.host A).read (d.host B) := by
  simp only [data, fill_eq]

lemma data_twist : d.data.twist (F := F) = d.share := by simp only [data, fill_eq]

lemma data_good : d.data.Good F where
  neutral X := (d.exists_host X).choose_spec.1
  rank_reg :=
    (R.rank_iso ((d.host (.leaf (.reg s))).iso (.pure d .reg))).trans d.rank
  twistLaw := by rw [d.data_twist]; exact d.share_law
  budget h := by rw [data_map, data_twist]; exact Host.budget _ _ h
  congr h e := by rw [data_map]; exact Host.congr _ _ h e
  id A := by rw [data_map]; exact Host.id _
  add h k := by rw [data_map]; exact Host.add _ _ h k
  seq h k := by rw [data_map, data_map, data_map]; exact Host.seq _ _ _ h k
  tensor {A B A' B' _ _} h k := by
    rw [data_map, data_map, data_map]
    exact Host.tensor (d.host A) (d.host B) (d.host A') (d.host B') h k
  braid A B := by rw [data_map]; exact Host.braid (d.host A) (d.host B)
  assoc A B C := by rw [data_map]; exact Host.assoc (d.host A) (d.host B) (d.host C)
  lUnit A := by rw [data_map]; exact Host.lUnit (d.host A)
  rUnit A := by rw [data_map]; exact Host.rUnit (d.host A)

lemma data_pole (t : ℝ) : d.data.twist (d.pole t) = d.place.twist t := by
  rw [data_twist, share_pole]

end Input
end OAI.NumberTheory.Langlands.OC
