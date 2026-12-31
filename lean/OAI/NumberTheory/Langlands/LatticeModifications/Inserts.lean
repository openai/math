module

public import OAI.NumberTheory.Langlands.LatticeModifications.Triangle
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Board inserts

A test using a fresh multiplier depends monotonically on that multiplier.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {α ι κ : Type}

namespace Palet

variable [Finite ι] [Finite κ] {X X' : ι → N} {Z Z' : κ → N} {G : Palet N C}
variable {A : ∀ i, G.Cut (X i)} {A' : ∀ i, G.Cut (X' i)}
variable {B : ∀ j, G.Cut (Z j)} {B' : ∀ j, G.Cut (Z' j)}

theorem moves_block {e : ∀ i, Mor (X i) (X' i)} (he : ∀ i, G.Moves (A i) (e i) (A' i)) :
    G.Moves (G.block A) (bipro.map e) (G.block A') := by
  apply (G.block_piled A).natural (G.block_piled A') he _ (bipro.incl_map e)
  exact (bipro.iso (fun i => (he i).iso.iso)).hom_isIso

theorem charge_eq {e : ∀ i, Mor (X i) (X' i)} {h : ∀ j, Mor (Z j) (Z' j)}
    {f : ∀ j i, Mor (X i) (Z j)} {f' : ∀ j i, Mor (X' i) (Z' j)}
    (he : ∀ i, G.Moves (A i) (e i) (A' i)) (hh : ∀ j, G.Moves (B j) (h j) (B' j))
    (sq : ∀ j i, f j i ≫ₐ h j = e i ≫ₐ f' j i) :
    G.charge A f B = G.charge A' f' B' := by
  apply (moves_block he).cost (moves_block hh)
  apply bipro.ext; intro j i
  simpa using sq j i

end Palet

namespace Mirror
open Palet RotorSet

variable {Y : α → N}

namespace Mixer

@[instance_reducible] def watch (r : Mixer Y) (D : N) : Mixer Y :=
  ⟨_, fun i => pad (r.send i) D⟩

open Classical in
@[instance_reducible] def insert (r : Mixer Y) (j : α) (x : Spigot (Y j)) : Mixer Y :=
  ⟨r.C ⊗ₒ x.carrier,
    fun i => if h : i = j then h ▸ last x.val r.C else pad (r.send i) x.carrier⟩

theorem insert_self (r : Mixer Y) (j : α) (x : Spigot (Y j)) :
    (r.insert j x).send j = last x.val r.C := by simp [insert]

theorem insert_ne (r : Mixer Y) (j : α) (x : Spigot (Y j)) {i} (h : i ≠ j) :
    (r.insert j x).send i = pad (r.send i) x.carrier := by simp [insert,h]

end Mixer

namespace BTrace

open CategoryTheory.Langlands

variable {X Z : N}

theorem eval_carry (t : BTrace Y X Z) (r s : Mixer Y) (g : Mor r.C s.C)
    (hg : ∀ i, Carries g (r.send i) (s.send i)) :
    t.eval r ≫ₐ Z ◁ₐ g = X ◁ₐ g ≫ₐ t.eval s := by
  induction t with
  | zero => simp [eval]
  | const => simp only [eval]; strings
  | step j f =>
    simp only [eval, plug]
    rw [← raₐ% wl_seq, hg]
    strings
  | sub _ _ ih il => rw [eval, eval, Mor.sub_seq, Mor.seq_sub, ih, il]
  | seq _ _ ih il => rw [eval, eval, Mor.seq_assoc, il, raₐ% ih]

theorem eval_watch (t : BTrace Y X Z) (r : Mixer Y) (D : N) :
    t.eval r ▷ₐ D ≫ₐ (tAssoc ..).hom = (tAssoc ..).hom ≫ₐ t.eval (r.watch D) := by
  induction t with
  | zero => simp [eval]
  | const => simp only [eval, Mixer.watch]; strings
  | step => simp only [eval, Mixer.watch, plug, pad]; strings
  | sub _ _ ih il => rw [eval, eval, sub_tMap, Mor.sub_seq, Mor.seq_sub, ih, il]
  | seq _ _ ih il => rw [eval, eval, wr_seq, Mor.seq_assoc, il, raₐ% ih]

variable (r : Mixer Y) (j : α)

def patch (t : BTrace Y X Z) : Bank (Y j) (X ⊗ₒ r.C) (Z ⊗ₒ r.C) :=
  fun x => (tAssoc ..).hom ≫ₐ t.eval (r.insert j x) ≫ₐ (tAssoc ..).inv

def pass (D : N) (f : Mor (X ⊗ₒ Y j) Z) : Mor ((X ⊗ₒ D) ⊗ₒ Y j) (Z ⊗ₒ D) :=
  (tAssoc ..).hom ≫ₐ X ◁ₐ (tBraid ..).hom ≫ₐ (tAssoc ..).inv ≫ₐ f ▷ₐ D

theorem paints (t : BTrace Y X Z) {a b : Bool} (h : t.Fits j a b) :
    Bank.Paints (t.patch r j) a b := by
  induction t generalizing a b with
  | zero =>
    unfold patch
    simp only [eval, Mor.zero_seq, Mor.seq_zero]
    exact Bank.nil
  | const f =>
    rw [Fits] at h; subst b
    convert Bank.straight (Y := Y j) (a := a) (f ▷ₐ r.C)
    simp only [patch, eval, Mixer.insert]
    strings
  | step i f =>
    rw [Fits] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨ne,rfl⟩
    · refine ⟨pass i r.C f, fun x => ?_⟩
      rw [patch,eval,Mixer.insert_self]
      simp only [pass, plug, Mixer.last, carry, pad]
      strings
    · convert Bank.straight (Y := Y j) (a := a) (plug (r.send i) f)
      rw [patch,eval,Mixer.insert_ne _ _ _ ne]
      simp only [plug,pad]
      strings
  | sub f g ih il =>
    rw [Fits] at h
    convert (ih h.1).sub (il h.2)
    simp only [patch,eval,Mor.sub_seq,Mor.seq_sub]
  | seq f g ih il =>
    rw [Fits] at h
    obtain ⟨_,ac,cb,hf,hg⟩ := h
    convert (ih hf).seq (il hg) ac cb
    simp only [patch, eval, Mor.seq_assoc, IsoA.inv_hom_seq]

end BTrace

namespace Board
variable [Finite ι] [Finite κ] {X : ι → N} {Z : κ → N}
variable (b : Board Y X Z) (G : Palet N C)
variable (A : ∀ i, G.Cut (X i)) (B : ∀ j, G.Cut (Z j))

theorem test_carry (r s : Mixer Y) (e : IsoA r.C s.C)
    (h : ∀ i, Carries e.hom (r.send i) (s.send i)) :
    b.test G A B r = b.test G A B s := by
  apply charge_eq (fun i => G.wl_wr (A i) e.hom_isIso) (fun j => G.wl_wr (B j) e.hom_isIso)
  exact fun j i => (b.entry j i).eval_carry r s e.hom h

theorem test_watch (r : Mixer Y) (D : N) :
    b.test G A B (r.watch D) = b.test G A B r * G.rank D := by
  symm
  rw [test, ← charge_wr]
  apply charge_eq (fun i => G.assoc_wr_wr (A i) _ _) (fun j => G.assoc_wr_wr (B j) _ _)
  exact fun j i => (b.entry j i).eval_watch r D

theorem test_insert (r : Mixer Y) (j : α) (x : Spigot (Y j)) :
    b.test G A B (r.insert j x) =
      Bank.price G (fun i => G.wr (A i) _) (fun k => G.wr (B k) _)
        (fun k i => (b.entry k i).patch r j) x := by
  symm
  apply charge_eq (fun i => G.assoc_wr_wr (A i) _ _) (fun j => G.assoc_wr_wr (B j) _ _)
  intro k i
  simp [BTrace.patch]

theorem insert_le (r : Mixer Y) (j : α) (x y : Spigot (Y j))
    (hb : b.Valid) (h : G.Beats x y) :
    b.test G A B (r.insert j y) ≤ b.test G A B (r.insert j x) := by
  obtain ⟨p,q,hb⟩ := hb j
  apply le_trans (b.test_insert G A B r j y).le
  apply le_trans _ (b.test_insert G A B r j x).ge
  exact Bank.cheaper G (fun i => G.wr (A i) r.C) (fun k => G.wr (B k) r.C)
    (fun k i => (b.entry k i).patch r j) p q (fun k i => BTrace.paints r j (b.entry k i) (hb k i)) h

end Board

namespace Mixer

variable {r s : Mixer Y}

theorem carries_last {P B D : N} (x : Spigot P) (g : Mor B D) :
    Carries (g ▷ₐ x.carrier) (last x.val B) (last x.val D) := by
  simp only [Carries, last, carry, pad]
  strings

theorem carries_insert (j : α) (x : Spigot (Y j)) (g : Mor r.C s.C)
    (h : ∀ i, i ≠ j → Carries g (r.send i) (s.send i)) (i : α) :
    Carries (g ▷ₐ _) ((r.insert j x).send i) ((s.insert j x).send i) := by
  by_cases e : i = j
  · subst i; rw [insert_self, insert_self]; exact carries_last x g
  · rw [insert_ne _ _ _ e, insert_ne _ _ _ e]
    exact (h i e).tensor _

theorem split_iff (j : α) (x : Spigot (Y j)) :
    r.Split j x ↔ ∃ (s : Mixer Y) (e : IsoA r.C (s.insert j x).C),
      ∀ i, Carries e.hom (r.send i) ((s.insert j x).send i) := by
  classical

  constructor
  · rintro ⟨B,e,hg,h⟩
    have hv (i) : ∃ w, i ≠ j → Carries e.hom (r.send i) (pad w _) := by
      by_cases k : i ≠ j
      · obtain ⟨w,h⟩ := h i k; exact ⟨w,fun _ => h⟩
      · exact ⟨0, fun k' => (k k').elim⟩
    choose w hw using hv
    refine ⟨⟨B,w⟩,e,fun i => ?_⟩
    by_cases k : i = j
    · subst i; rw [insert_self]; exact hg
    · rw [insert_ne _ _ _ k]; exact hw i k
  · rintro ⟨s,e,h⟩
    exact ⟨s.C,e, by simpa only [insert_self] using h j, fun i k =>
      ⟨_, by simpa only [insert_ne _ _ _ k] using h i⟩⟩

def passOver (B D F : N) : IsoA ((B ⊗ₒ D) ⊗ₒ F) ((B ⊗ₒ F) ⊗ₒ D) :=
  (tAssoc ..).trans (((IsoA.refl _).tensor (tBraid ..)).trans (tAssoc ..).symm)

theorem carries_swap (r : Mixer Y) (j : α) (x y : Spigot (Y j)) (i) :
    Carries (passOver _ _ _).hom
      (((r.insert j x).insert j y).send i) (((r.insert j y).watch x.carrier).send i) := by
  change Carries _ _ (pad ((r.insert j y).send i) x.carrier)
  by_cases h : i = j
  · subst i
    rw [insert_self,insert_self]
    simp only [Carries, last, carry, pad, passOver, insert]
    strings
  · rw [insert_ne _ _ _ h, insert_ne _ _ _ h, insert_ne _ _ _ h]
    simp only [Carries, pad, passOver]
    strings

end Mixer

namespace Board
variable [Finite ι] [Finite κ] {X : ι → N} {Z : κ → N}
variable (b : Board Y X Z) (G : Palet N C)
variable (A : ∀ i, G.Cut (X i)) (B : ∀ j, G.Cut (Z j))

theorem insert_carry (j : α) (x : Spigot (Y j)) (r s : Mixer Y) (e : IsoA r.C s.C)
    (h : ∀ i, i ≠ j → Carries e.hom (r.send i) (s.send i)) :
    b.test G A B (r.insert j x) = b.test G A B (s.insert j x) :=
  b.test_carry G A B _ _ (e.tensor (.refl _)) (Mixer.carries_insert j x e.hom h)

theorem fresh {r : Mixer Y} {j : α} {x : Spigot (Y j)}
    (hr : r.Split j x) (hx : G.rank x.carrier = 1) :
    b.test G A B (r.insert j x) = b.test G A B r := by
  obtain ⟨s,e,h⟩ := (Mixer.split_iff ..).mp hr
  rw [b.test_carry G A B _ _ e h,
      b.insert_carry G A B j x _ (s.insert j x) e (fun i _ => h i),
      b.test_carry G A B _ ((s.insert j x).watch x.carrier) (Mixer.passOver ..)
        (Mixer.carries_swap s j x x), test_watch, hx, mul_one]

theorem exchange {r s : Mixer Y} {j : α} {x y : Spigot (Y j)}
    (hb : b.Valid) (hr : r.Split j x) (hs : s.Split j y)
    (e : IsoA r.C s.C) (h : ∀ i, i ≠ j → Carries e.hom (r.send i) (s.send i))
    (hy : G.Beats x y) :
    b.test G A B s ≤ b.test G A B r := by
  rw [← fresh _ _ _ _ hr hy.rank, ← fresh _ _ _ _ hs hy.rank',
      b.insert_carry G A B j x r s e h]
  exact b.insert_le G A B s j x y hb hy

end Board
end Mirror
end OAI.NumberTheory.Langlands.LatticeModifications
