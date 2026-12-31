module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.LatticeModifications.Posture.Pen
import OAI.NumberTheory.Langlands.LatticeModifications.Payload.Paint

/-!
# Wearing a spectator on a Written active leg

Propagation of a movement edge after one or two left factors,
with an auxiliary spectator carried on the right. Rebracketed
postures keep track of the spectator. Evaluates across a biproduct
seam with cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {X Y Z W : N} {g h j k g' k' : G}
variable {x y z : Atom N G}

theorem Payload.wrap {V : N} (f : Mor (F X) (F (V ⊗ₒ Y))) (W Z : N) :
    via (wr A (wr A f W) Z) (tAssoc _ _ _).symm (tAssoc _ _ _).symm =
      wr A f (W ⊗ₒ Z) := by
  unfold via wr
  simp only [IsoA.symm_hom, IsoA.symm_inv]
  streams A [aid _] <;> strings

namespace Posture

/-- Take a new left factor, treating its auxiliary as spectator. -/
@[instance_reducible]
def pin (a : Posture x g X) (z : Atom N G) (e : z.g + g = k) :
    Posture (z.mul x) k (X ⊗ₒ z.aux) :=
  ((refl z).mul a e).via (tBraid _ _)

@[instance_reducible]
def repin (a : Posture x g (X ⊗ₒ W)) (z : Atom N G) (e : z.g + g = k) :
    Posture (z.mul x) k (X ⊗ₒ W ⊗ₒ z.aux) :=
  (a.pin z e).via (tAssoc _ _ _).symm

variable {f : Mor (F X) (F (R.v h ⊗ₒ Y))} {t : Ent R A x y}

theorem Writes.pin {a : Posture x g X} {b : Posture y k Y}
    (u : a.Writes b f t) (z : Atom N G) (e : z.g + g = g') (d : z.g + k = k') :
    (a.pin z e).Writes (b.pin z d) (Payload.wr A f z.aux) (t.wl z) := by
  unfold Posture.pin
  rw [← Payload.wl_via]
  exact (u.wl (refl z) e d).via _ _

theorem Writes.repin {a : Posture x g (X ⊗ₒ W)} {b : Posture y k (Y ⊗ₒ W)}
    (u : a.Writes b (Payload.wr A f W) t)
    (z : Atom N G) (e : z.g + g = g') (d : z.g + k = k') :
    (a.repin z e).Writes (b.repin z d) (Payload.wr A f (W ⊗ₒ z.aux)) (t.wl z) := by
  unfold Posture.repin
  rw [← Payload.wrap]
  exact (u.pin z e d).via _ _

theorem writes_refl {f : Mor (F x.aux) (F (R.v h ⊗ₒ y.aux))}
    (e : h = y.g - x.g)
    (d : t = (Car.mk (f ≫ₐ F.map (tBraid _ _).hom)).regrade e) :
    (refl x).Writes (refl y) f t := by
  rw [d]
  refine ⟨by rw [e,add_sub_cancel],?_⟩
  simp [write,writeCar,refl]

end Posture
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

open Supply

namespace Dial

variable {I J : Type} [Fintype J]
variable {M : Machine I} {i : I}
variable {p q : Pkt (M.N i) Grade}
variable {A B D : J → Tokens} {X Y E : J → M.N i}
variable (a : Dial M i p A (fun j => X j ⊗ₒ E j))
variable (b : Dial M i q B (fun j => Y j ⊗ₒ E j))

/-- Cable with spectator. -/
def lapelCord (o : Lamp (M.bench i)) :
    Cable (fun j => o.eval ((M.V i (A j) ⊗ₒ X j) ⊗ₒ E j)) (o.eval (M.wire i p)) :=
  (a.cord o).via fun _ => o.eval.iso (tAssoc ..)

/-- Seam with spectator. -/
def lapel {o : Lamp (M.bench i)} (w : o.eye.Power) :
    (Lamp.mixer w E).fuse.Seam
      (fun j => o.eval (M.V i (A j) ⊗ₒ X j)) (o.eval (M.wire i p)) :=
  Lamp.coil w E (a.lapelCord o)

theorem lapel_cut {l : Lamps M} (w : (l i).eye.Power) (g : (l i).Bright)
    (P : Plate l) (r : p.idx → Slip M i) :
    (a.lapel w).Cut
      (fun j => (l i).wr (P.signed i (A j) (r (a.idx j))) (X j))
      (P.packet i p r) := by
  rw [lapel,Fuse.Seam.Cut,← a.cord_cut g]
  refine (g.coil_cut _ _ _ _).trans ?_
  apply eq_of_forall_ge_iff; intro U
  rw [Cable.cut_le,Cable.cut_le]
  dsimp only [lapelCord,Cable.via,AF.iso]
  simp only [Mor.seq_push,g.wr_assoc]

variable {a b}
variable {f : ∀ j, (M.bench i).Arr (X j) (M.V i (D j) ⊗ₒ Y j)}
variable {h : Mat (M.R i) (M.bench i).A p q}

theorem Writes.lapel {o : Lamp (M.bench i)}
    (u : a.Writes b (D := D) (fun j => Payload.wr (M.bench i).A (f j) (E j)) h)
    (w : o.eye.Power) :
    (a.lapel w).Arrow (b.lapel w)
      (fun j => o.eye.map (Payload.act (M.bench i).A (f j) ((M.book i).mul (A j) (D j) (B j))))
      (o.eye.map (M.fire i h)) := by
  rw [Dial.lapel,Dial.lapel,Lamp.coil_arrow]
  intro j
  dsimp only [lapelCord,Cable.via,AF.iso]
  apply (b.cord o).ext_in; intro k
  rw [Mor.seq_assoc,Mor.seq_assoc,cord_cell,← o.eye.map_wr]
  obtain rfl|ne := eq_or_ne j k
  · rw [u.entry, Mor.seq_assoc,Mor.seq_assoc,Cable.diag,Mor.seq_aid]
    have v := congrArg o.eye.map (Payload.act_wr (A := (M.bench i).A) (f j)
      ((M.book i).mul (A j) (D j) (B j)) (E j))
    rw [Bench.Eye.map_seq,Bench.Eye.map_seq] at v
    exact v.symm
  · rw [u.zero ne, Mor.seq_assoc,Mor.seq_assoc,Cable.off _ ne]
    simp

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
