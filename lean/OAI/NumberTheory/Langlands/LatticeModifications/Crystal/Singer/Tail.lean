module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Reed
public import OAI.NumberTheory.Langlands.Length.Profile

/-! Tails and profiles of cuts. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] {X Y : C}

@[simp] theorem tail_zero (x : Sb X) : tail 0 x = x := by
  rw [tail, tau_zero, Mor.aid_push]

@[simp] theorem tail_bot (t) : tail t (⊥ : Sb X) = ⊥ := Mor.push_bot _

theorem tail_sup (t) (x y : Sb X) : tail t (x ⊔ y) = tail t x ⊔ tail t y :=
  Mor.push_sup _ _ _

theorem tail_mono (t) : Monotone (tail t : Sb X → _) := Mor.push_mono _

theorem tail_add {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Sb X) :
    tail (s+t) x = tail t (tail s x) := by
  rw [tail, tau_add hs ht, Mor.seq_push]; rfl

theorem tail_push (f : Mor X Y) (t) (x : Sb X) :
    tail t (f.push x) = f.push (tail t x) := by
  rw [tail, ← Mor.seq_push, ← tau_nat, Mor.seq_push]; rfl

theorem tail_eq (x : Sb X) (t) :
    tail t x = x.incl.push (D t x.obj) := by
  rw [← tau_range, ← Mor.range_seq, tau_nat, Mor.range_seq, Sb.range_incl]; rfl

theorem tail_le (t) (x : Sb X) : tail t x ≤ x := by
  rw [tail_eq]
  exact (Mor.push_le_range ..).trans_eq x.range_incl

theorem killed_iff_tail {t} {x : Sb X} : Killed t x.obj ↔ tail t x = ⊥ := by
  rw [tail_eq, ← Mor.push_bot x.incl]
  exact (Function.LeftInverse.injective x.incl_monic.pull_push).eq_iff.symm

theorem tail_finset_sup {α : Type*} (t) (s : Finset α) (x : α → Sb X) :
    tail t (s.sup x) = s.sup fun i ↦ tail t (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.sup_insert, tail_sup, ih]

variable [Measured C]

theorem rk_tail (x : Sb X) (t) :
    rk (tail t x) = rk x - (len C).h x.obj t := by
  rw [tail_eq, Sb.rk_eq, Length.sb_push_monic _ x.incl_monic, Length.sb_D]
  rfl

theorem gap_tail (x : Sb X) (t) :
    gap x (tail t x) = (len C).h x.obj t := by
  rw [gap_eq, sup_eq_left.mpr (tail_le ..), rk_tail]; ring

theorem h_proj (x c : Sb X) (t) :
    (len C).h (c.proj.push x).obj t = gap x (c ⊔ tail t x) := by
  rw [← gap_tail, tail_push, Mor.gap_gc, Mor.pull_push, Sb.ker_proj, sup_comm]

theorem h_tail (x c : Sb X) (t) :
    (len C).h (c.proj.push x).obj t = gap x c - gap (tail t x) c := by
  rw [h_proj, gap_eq, sup_left_comm, sup_eq_left.mpr (tail_le ..), gap_eq, gap_eq,
    sup_comm c x, sup_comm c (tail t x)]
  ring

variable [(len C).DepthBounded]

theorem crown_nonneg (x : Sb X) : 0 ≤ crown x :=
  (len C).profile_nonneg ..

theorem crown_push (f : Mor X Y) (x : Sb X) : crown (f.push x) ≤ crown x := by
  apply (len C).profile_zero_mono
  intro t _
  rw [← gap_tail, ← gap_tail, tail_push]
  exact f.gap_push ..

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
