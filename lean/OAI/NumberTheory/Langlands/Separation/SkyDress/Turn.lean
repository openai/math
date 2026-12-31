module

public import OAI.NumberTheory.Langlands.Separation.Words
public import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Tensor slots / adjacent swaps

Indexing tensor powers with **first argument** the shared auxiliary.
All tensor conventions fixed concretely: associate left, append at right,
swaps of adjacent slots (generating all placements together with append).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.SkyDress

open scoped Ac IsoA


variable {C : Ac} [Tensor C]

/-- Auxiliary to auxiliary with n slots. -/
@[implicit_reducible] def slots (W : C) : ℕ → AF C C
  := Nat.rec (.id _) (fun _ f => f.seq (tRight W))

/-- Swap slots at end of tensor word. -/
def exchange (X Y : C) : IsoA ((X ⊗ₒ Y) ⊗ₒ Y) ((X ⊗ₒ Y) ⊗ₒ Y) :=
  tAssoc _ _ _ ≫ᵢₐ .refl X ⊗ᵢₐ tBraid Y Y ≫ᵢₐ (tAssoc _ _ _).symm

/-- Adjacent swap of slots. -/
inductive Turn : ℕ → Type
  | near (n) : Turn (n+2)
  | far {n} (t : Turn n) : Turn (n+1)

namespace Turn

/-- Tensor isomorphism exchanging the two slots. -/
def braid (W X : C) : {n : ℕ} → Turn n → IsoA (slots W n X) (slots W n X)
  | _, near n => exchange (slots W n X) W
  | _, far t => braid W X t ⊗ᵢₐ .refl W

/-- Permutation of the slots. -/
def perm : {n : ℕ} → Turn n → Equiv.Perm (Fin n)
  | _, near n => Equiv.swap (Fin.last n).castSucc (Fin.last _)
  | _, far t => grow (perm t)
where
  grow {n} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) := {
    toFun := Fin.lastCases (Fin.last _) (fun i => (p i).castSucc)
    invFun := Fin.lastCases (Fin.last _) (fun i => (p.symm i).castSucc)
    left_inv i := by cases i using Fin.lastCases <;> simp
    right_inv i := by cases i using Fin.lastCases <;> simp
  }

end Turn

theorem exchange_nat {X Y X' Y' : C}
    (f : Mor X X') (g h : Mor Y Y') :
    (f ⊗ₐ g) ⊗ₐ h ≫ₐ (exchange _ _).hom =
      (exchange _ _).hom ≫ₐ (f ⊗ₐ h) ⊗ₐ g := by
  simp only [exchange, IsoA.trans_hom, IsoA.tensor_hom, IsoA.symm_hom, IsoA.refl_hom,
    Mor.seq_assoc]
  rw [← Mor.seq_assoc, tAssoc_nat, Mor.seq_assoc, ← Mor.seq_assoc (f ⊗ₐ g ⊗ₐ h),
    tMap_seq_tMap, tBraid_nat, Mor.seq_aid, ← Mor.aid_seq f, tMap_seq, Mor.seq_assoc (_ ⊗ₐ _),
    tAssoc_inv_nat, Mor.aid_seq]

variable {n : ℕ}

theorem Turn.braid_nat (t : Turn n) (W : C) {X X' : C} (f : Mor X X') :
    (slots W n).map f ≫ₐ (t.braid W X').hom =
      (t.braid W X).hom ≫ₐ (slots W n).map f := by
  induction t with
  | near n => exact exchange_nat ((slots W n).map f) _ _
  | @far n t ih =>
    change (slots W n).map f ▷ₐ W ≫ₐ (t.braid W X').hom ▷ₐ W =
      (t.braid W X).hom ▷ₐ W ≫ₐ (slots W n).map f ▷ₐ W
    rw [← wr_seq, ← wr_seq, ih]

def peel (L n : ℕ) : Words L (n+1) ≃ Bits L × Words L n :=
  (Fin.snocEquiv _).symm

def Turn.word (t : Turn n) (L : ℕ) : Equiv.Perm (Words L n) :=
  t.perm.arrowCongr (.refl _)

variable {L : ℕ}

theorem Turn.word_apply (t : Turn n) (x : Words L n) (i) :
    t.word L x i = x (t.perm.symm i) := rfl

@[simp] theorem peel_last (u : Bits L × Words L n) :
    (peel L n).symm u (Fin.last _) = u.1 := by simp [peel, Fin.snocEquiv_apply]

@[simp] theorem peel_castSucc (u : Bits L × Words L n) (i : Fin n) :
    (peel L n).symm u i.castSucc = u.2 i := by simp [peel, Fin.snocEquiv_apply]

theorem Turn.word_far (t : Turn n) (a : Bits L) (x : Words L n) :
    t.far.word L ((peel L n).symm (a,x)) =
      (peel L n).symm (a, t.word L x) := by
  funext i
  cases i using Fin.lastCases <;> simp [word_apply, perm, perm.grow]

theorem Turn.word_near (a b : Bits L) (x : Words L n) :
    (near n).word L ((peel L _).symm (a, (peel L _).symm (b,x))) =
      (peel L _).symm (b, (peel L _).symm (a,x)) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [word_apply, perm]
  | cast i =>
    cases i using Fin.lastCases with
    | last => simp [word_apply, perm]
    | cast i =>
      simp [word_apply, perm, Equiv.swap_apply_of_ne_of_ne, Fin.castSucc_ne_last]

end OAI.NumberTheory.Langlands.Separation.SkyDress
