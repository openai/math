module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tabulate
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Edict parcels and labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι} {h : Heading D ι}

namespace Edict

theorem ok {p} (a : Parcel M e.st e.roles p) : e.loom.OK p :=
  ⟨a,True.intro⟩

theorem ok_one : e.loom.OK 1 := ok Parcel.one

theorem ok_mul {p q} (a : e.loom.OK p) (b : e.loom.OK q)
    (d : Fresh e.st.U p.box q.box) : e.loom.OK (p*q) :=
  ok (a.toParcel.mul b.toParcel d)

theorem parcel (p : e.Packet) : Parcel M e.st e.roles p.val :=
  (show e.loom.OK _ from p.ok).toParcel

end Edict

variable {F : Face}

namespace Heading.Valid

variable (v : h.Valid F)

@[instance_reducible]
def rating : Entry I D →+ (ι → ℚ) :=
  AddMonoidHom.mk' h.lab (fun _ _ => v.label_add ..)

include v

theorem lab_add (a b : Entry I D) : h.lab (a+b) = h.lab a + h.lab b :=
  v.label_add ..

theorem lab_zero : h.lab (0 : Entry I D) = 0 :=
  map_zero v.rating

theorem lab_neg (a : Entry I D) : h.lab (-a) = -h.lab a :=
  map_neg v.rating _

theorem lab_sub (a b : Entry I D) : h.lab (a-b) = h.lab a - h.lab b :=
  map_sub v.rating ..

theorem lab_nsmul (n : ℕ) (a : Entry I D) : h.lab (n • a) = n • h.lab a :=
  map_nsmul v.rating _ _

theorem live {a : Entry I D} (s : F.supports a.width)
    (p : h.cone.Pos (Lab.qr (h.lab a))) : h.Live a :=
  v.live_of_pos s p

theorem both {a b : Entry I D} (x : h.Live a) (y : h.Live b) : h.Live (a+b) :=
  v.live_add x y

theorem white {a : Entry I D} (x : h.Live a) : F.White a.width :=
  (v.bright x).1

end Heading.Valid

namespace Context

variable {x : Context M D}

theorem OK.live (a : x.OK e.st) (v : e.head.Valid e.st.F) (p : e.Packet)
    (u : e.head.cone.Pos (Lab.qr (e.head.lab x.pre.tag) +
      Lab.qr (e.program.test.label p))) :
    x.live e e.head p := by
  unfold Context.live
  rw [Sheet.mul_tag, tag]
  apply v.live
  · exact a.parcel.approaches.supports.add (Edict.parcel p).approaches.supports
  · rw [v.lab_add, map_add]; exact u

theorem OK.tail (a : x.OK e.st) (v : e.head.Valid e.st.F) :
    e.program.test.Tail (x.live e e.head) := by
  refine ⟨-Lab.qr (e.head.lab x.pre.tag), fun p h => a.live v p ?_⟩
  rw [sub_neg_eq_add, add_comm] at h
  exact h

end Context

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
