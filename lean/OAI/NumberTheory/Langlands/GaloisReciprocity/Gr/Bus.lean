module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Banks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The layer bus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith} {n : ℕ}

/-- A direct sum of bundles. -/
structure Bus (X : Fin n → R.Bundle) where
  Y : R.Bundle
  bank : Banks (fun i => (X i).obj) Y.obj
  ext' {Z} {f g : Mor Y.obj Z} : (∀ i, bank.put i ≫ₐ f = bank.put i ≫ₐ g) → f = g
  deg : Y.deg = ∑ i, (X i).deg
  rank : Y.rank = ∑ i, (X i).rank
  plus [R.Coherent] : Y.dPlus 0 = ∑ i, (X i).dPlus 0

namespace Bus

private theorem plus_zero [R.Coherent] : (0 : R.Bundle).dPlus 0 = 0 := by
  let z : R.Bundle := 0
  have hz : IsZeroA z.obj := IsZeroA.zero _
  have h : IsZeroA (bip z.obj z.obj) := by
    apply bip.ext_out
    all_goals exact (hz.eq_from _).trans (hz.eq_from _).symm
  have := (z.bip z).dPlus_iso z (h.iso hz) 0
  rw [Bundle.dPlus_bip, add_eq_right] at this
  exact this

private theorem nil (X : Fin 0 → R.Bundle) : Nonempty (Bus X) := by
  let z : R.Bundle := 0
  have hz : IsZeroA z.obj := IsZeroA.zero _
  let b : Banks (fun i => (X i).obj) z.obj :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun {i} => i.elim0⟩
  refine ⟨z, b, (fun _ => (hz.eq_from _).trans (hz.eq_from _).symm), ?_, ?_, ?_⟩
  · simp; exact R.deg_zero
  · simp; exact R.rank_zero
  · intro; simpa using plus_zero (R := R)

private theorem succ (X : Fin (n+1) → R.Bundle) (b : Bus fun i => X i.succ) :
    Nonempty (Bus X) := by
  let Y := (X 0).bip b.Y
  let p : ∀ i, Mor (X i).obj Y.obj :=
    Fin.cases bip.inl (fun i => b.bank.put i ≫ₐ bip.inr)
  let q : ∀ i, Mor Y.obj (X i).obj :=
    Fin.cases bip.fst (fun i => bip.snd ≫ₐ b.bank.pop i)
  have self (i) : p i ≫ₐ q i = aid _ := by
    cases i using Fin.cases with
    | zero => exact bip.inl_fst ..
    | succ i =>
      change (b.bank.put i ≫ₐ bip.inr (X := (X 0).obj)) ≫ₐ bip.snd ≫ₐ b.bank.pop i = _
      rw [Mor.seq_assoc, ← Mor.seq_assoc bip.inr, bip.inr_snd, Mor.aid_seq, Banks.self]
  have diff {i j} (h : i ≠ j) : p i ≫ₐ q j = 0 := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (h rfl).elim
    · rename_i j
      change bip.inl ≫ₐ bip.snd ≫ₐ b.bank.pop j = _
      rw [← Mor.seq_assoc, bip.inl_snd, Mor.zero_seq]
    · rename_i i
      change (b.bank.put i ≫ₐ bip.inr (X := (X 0).obj)) ≫ₐ bip.fst = _
      rw [Mor.seq_assoc, bip.inr_fst, Mor.seq_zero]
    · rename_i i j
      change (b.bank.put i ≫ₐ bip.inr (X := (X 0).obj)) ≫ₐ bip.snd ≫ₐ b.bank.pop j = _
      rw [Mor.seq_assoc, ← Mor.seq_assoc bip.inr, bip.inr_snd, Mor.aid_seq]
      exact b.bank.diff fun e => h (congrArg _ e)

  refine ⟨Y, ⟨p, q, self, diff⟩, ?_, ?_, ?_, ?_⟩
  · intro Z f g h
    refine bip.ext_out (h 0) (b.ext' fun i => ?_)
    rw [← Mor.seq_assoc, ← Mor.seq_assoc]
    exact h i.succ
  · rw [Fin.sum_univ_succ, ← b.deg]
    exact R.deg_bip _ _
  · rw [Fin.sum_univ_succ, ← b.rank]
    exact R.rank_bip _ _
  · intro
    rw [Fin.sum_univ_succ, ← b.plus]
    exact (X 0).dPlus_bip ..

instance (X : Fin n → R.Bundle) : Nonempty (Bus X) := by
  induction n with
  | zero => exact nil X
  | succ n ih => exact succ X (ih _).some

variable {X X' X'' : Fin n → R.Bundle} (b : Bus X) (c : Bus X') (d : Bus X'')

def map (f : ∀ i, Mor (X i).obj (X' i).obj) : Mor b.Y.obj c.Y.obj :=
  b.bank.desc fun i => f i ≫ₐ c.bank.put i

theorem put_map (f : ∀ i, Mor (X i).obj (X' i).obj) (i) :
    b.bank.put i ≫ₐ b.map c f = f i ≫ₐ c.bank.put i :=
  b.bank.put_desc (fun i => f i ≫ₐ _) i

theorem map_id : b.map b (fun _ => aid _) = aid _ :=
  b.ext' fun i => by rw [put_map, Mor.aid_seq, Mor.seq_aid]

theorem map_seq (f : ∀ i, Mor (X i).obj (X' i).obj)
    (g : ∀ i, Mor (X' i).obj (X'' i).obj) :
    b.map d (fun i => f i ≫ₐ g i) = b.map c f ≫ₐ c.map d g :=
  b.ext' fun i => by rw [put_map, ← Mor.seq_assoc _ (b.map c f), put_map,
    Mor.seq_assoc, Mor.seq_assoc, put_map]

end Bus

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
