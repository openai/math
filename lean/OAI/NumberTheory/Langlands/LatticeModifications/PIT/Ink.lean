module

import OAI.NumberTheory.Langlands.LatticeModifications.Shank
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dial.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
import OAI.NumberTheory.Langlands.LatticeModifications.Posture.Pen
import OAI.NumberTheory.Langlands.LatticeModifications.Payload.Paint
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Diagonal ink rules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I J K : Type} {M : Machine I} {i : I}

theorem Machine.bookMul {A B C : Tokens} (h : deg A + deg B = deg C) :
    (M.book i).mul A B C = (M.R i).mul h := by
  dsimp only [book, Graded.book]; rw [dite_eq_left h]

namespace Dial

variable {p q r : Pkt (M.N i) Grade}
variable {A B D : J → Tokens} {X Y : J → M.N i}
variable {C : K → Tokens} {Z : K → M.N i}
variable (c : Dial M i r C Z)
variable {g : Mat (M.R i) (M.bench i).A p q}

namespace Writes

variable {a : Dial M i p A X} {b : Dial M i q B Y}
variable {f : ∀ j, (M.bench i).Arr (X j) (M.V i (D j) ⊗ₒ Y j)}
variable (w : a.Writes b f g)
include w

theorem gain j : deg (A j) + deg (D j) = deg (B j) := (w.diag j).gain

theorem entry j :
    a.entry b g j j =
      Payload.act (M.bench i).A (f j) ((M.book i).mul (A j) (D j) (B j)) := by
  rw [Machine.bookMul (w.gain j)]
  exact (w.diag j).read

theorem zero {j k} (ne : j ≠ k) :
    a.entry b g j k = 0 := by
  rw [Dial.entry, Posture.read, w.off ne, Ent.eval_zero]
  simp
  rfl

theorem reindex (e : K ≃ J) :
    (a.reindex e).Writes (b.reindex e) (fun k => f (e k)) g :=
  ⟨fun _ => w.diag _, fun h => w.off (e.injective.ne h)⟩

theorem via {X' Y' : J → M.N i} (d : ∀ j, IsoA (X' j) (X j)) (e : ∀ j, IsoA (Y' j) (Y j)) :
    (a.via d).Writes (b.via e) (fun j => Payload.via (f j) (d j) (e j)) g :=
  ⟨fun j => (w.diag j).via _ _, fun h => w.off h⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem wr {S T : J × K → Tokens}
    (d : ∀ j k, deg (A j) + deg (C k) = deg (S (j,k)))
    (e : ∀ j k, deg (B j) + deg (C k) = deg (T (j,k))) :
    (a.mul c d).Writes (b.mul c e)
      (fun jk => Payload.wr (M.bench i).A (f jk.1) (Z jk.2)) (g.wr r) := by
  constructor
  · rintro ⟨j,k⟩
    dsimp only [mul,Equiv.coe_fn_mk]
    rw [Mat.wr_same]
    exact (w.diag j).wr _ _ _
  · rintro ⟨j,k⟩ ⟨j',k'⟩ ne
    dsimp only [mul,Equiv.coe_fn_mk]
    obtain rfl|h := eq_or_ne k k'
    · rw [Mat.wr_same, w.off, Ent.wr_zero]
      exact fun e => ne (Prod.ext e rfl)
    · rw [Mat.wr_ne _ _ _ _ (c.idx.injective.ne h)]

set_option backward.isDefEq.respectTransparency.types false in
theorem wl {S T : K × J → Tokens}
    (d : ∀ k j, deg (C k) + deg (A j) = deg (S (k,j)))
    (e : ∀ k j, deg (C k) + deg (B j) = deg (T (k,j))) :
    (c.mul a d).Writes (c.mul b e)
      (fun jk => Payload.wl (M.bench i).A (f jk.2) (Z jk.1)) (g.wl r) := by
  constructor
  · rintro ⟨k,j⟩
    dsimp only [mul,Equiv.coe_fn_mk]
    rw [Mat.wl_same]
    exact (w.diag j).wl _ _ _
  · rintro ⟨k,j⟩ ⟨k',j'⟩ ne
    dsimp only [mul,Equiv.coe_fn_mk]
    obtain rfl|h := eq_or_ne k k'
    · rw [Mat.wl_same, w.off, Ent.wl_zero]
      exact fun e => ne (Prod.ext rfl e)
    · rw [Mat.wl_ne _ _ _ _ (c.idx.injective.ne h)]

end Writes

namespace Ink

variable {a : Dial M i p A X} {b : Dial M i q B X}
variable {v : ∀ j, EntryCoin M i (D j)}
variable (w : a.Ink b v g)
include w

theorem writes :
    a.Writes b (fun j => Payload.carry (M.bench i).A (v j) (X j)) g := w

theorem diagonal [Fintype J] :
    a.Diagonal b g (fun j => put M i (A j) (D j) (B j) (v j)) where
  diag j := (w.writes.entry j).trans (Payload.act_carry ..)
  off := w.writes.zero

theorem reindex (e : K ≃ J) :
    (a.reindex e).Ink (b.reindex e) (fun k => v (e k)) g :=
  w.writes.reindex _

theorem via {Y : J → M.N i} (d : ∀ j, IsoA (Y j) (X j)) :
    (a.via d).Ink (b.via d) v g := by
  rw [Ink]
  simpa only [Payload.via_carry] using w.writes.via d d

theorem wr {S T : J × K → Tokens}
    (d : ∀ j k, deg (A j) + deg (C k) = deg (S (j,k)))
    (e : ∀ j k, deg (B j) + deg (C k) = deg (T (j,k))) :
    (a.mul c d).Ink (b.mul c e) (fun jk => v jk.1) (g.wr r) := by
  rw [Ink]
  simpa only [Payload.wr_carry] using w.writes.wr c d e

theorem wl {S T : K × J → Tokens}
    (d : ∀ k j, deg (C k) + deg (A j) = deg (S (k,j)))
    (e : ∀ k j, deg (C k) + deg (B j) = deg (T (k,j))) :
    (c.mul a d).Ink (c.mul b e) (fun jk => v jk.2) (g.wl r) := by
  rw [Ink]
  simpa only [Payload.wl_carry] using w.writes.wl c d e

end Ink

private theorem supports_rg {s t X Y} (u : Car (M.R i) (M.bench i).A s X Y)
    (e : s = t) {r} (h : (M.bench i).s.Supports r u.arr) :
    (M.bench i).s.Supports r (u.regrade e).arr := by subst t; exact h

theorem Writes.supports {a : Dial M i p A X} {b : Dial M i q B Y}
    {f : ∀ j, (M.bench i).Arr (X j) (M.V i (D j) ⊗ₒ Y j)}
    (w : a.Writes b f g) {r}
    (h : ∀ j, (M.bench i).s.Supports r (f j)) (j k) :
    (M.bench i).s.Supports r (g.at j k).arr := by
  obtain ⟨j,rfl⟩ := a.idx.surjective j
  obtain ⟨k,rfl⟩ := b.idx.surjective k
  obtain rfl|ne := eq_or_ne j k
  · erw [(w.diag j).eq, Posture.write]
    apply supports_rg
    erw [Posture.writeCar, Car.arr_mk]
    exact ((M.bench i).s.supports_passive ..).seq
      ((h j).seq ((M.bench i).s.supports_passive ..))
  · rw [w.off ne]
    exact (M.bench i).s.supports_zero ..

theorem Ink.supports {a : Dial M i p A X} {b : Dial M i q B X}
    {f : ∀ j, EntryCoin M i (D j)}
    (w : a.Ink b f g) {r}
    (h : ∀ j, (M.bench i).s.Supports r (f j)) (j k) :
    (M.bench i).s.Supports r (g.at j k).arr :=
  w.writes.supports (fun l => ((M.bench i).s.supports_passive ..).seq ((h l).wr _)) ..

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
