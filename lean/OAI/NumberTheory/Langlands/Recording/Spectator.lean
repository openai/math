module

public import OAI.NumberTheory.Langlands.RecordingScript
public import OAI.NumberTheory.Langlands.Backstage.Lift.BackstageRight
public import OAI.CategoryTheory.Langlands.AllSplit

/-! # Splitting off a known batch of matches

For P4. If a subset of matches are the same in all sectors, the corresponding
graded cells are just common tensor factors; the recorded cut factors as
the spectator recorded cut tensored by them. Also identifies active lifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Spectator

open CategoryTheory.Langlands

open scoped Ac
open Equiv Backstage

variable {I J K L S : Type}

/-- Factor the permutation according to left reindexing e and right f,
with K the fixed matches. -/
structure Factors (e f : J ⊕ K ≃ I) (p : Perm I) (q : Perm J) : Prop where
  inl (j) : p (e (.inl j)) = f (.inl (q j))
  inr (k) : p (e (.inr k)) = f (.inr k)

lemma factors_of_fixed (e f : J ⊕ K ≃ I) (p : Perm I)
    (h : ∀ k, p (e (.inr k)) = f (.inr k)) :
    ∃ q, Factors e f p q := by
  have ex (j) : ∃ j', p (e (.inl j)) = f (.inl j') := by
    obtain ⟨j'|k, hj⟩ := f.surjective (p (e (.inl j)))
    · exact ⟨j', hj.symm⟩
    · rw [← h] at hj
      cases e.injective (p.injective hj)
  choose q hq using ex
  have hb : Function.Bijective q := by
    constructor
    · intro i j hij
      have : p (e (.inl i)) = p (e (.inl j)) := by rw [hq, hq, hij]
      exact Sum.inl.inj (e.injective (p.injective this))
    · intro j
      obtain ⟨j'|k,hj⟩ := (e.trans p).surjective (f (.inl j))
      · exact ⟨j', Sum.inl.inj (f.injective ((hq j').symm.trans hj))⟩
      · cases f.injective ((h k).symm.trans hj)
  exact ⟨ofBijective q hb, hq, h⟩

variable [Finite I] [Finite J] [Finite K] [Finite S]
variable {C M : Ac.{0}} [Tensor C] {W : Backstage C M}

abbrev rest (e : J ⊕ K ≃ I) (Y : I → C) := tAll fun k => Y (e (.inr k))

abbrev box (X : S → C) (Y : I → C) := bipro (fun s => X s ⊗ₒ tAll Y)

def split (e : J ⊕ K ≃ I) (X : S → C) (Y : I → C) :
    IsoA (box X Y) (box X (fun j => Y (e (.inl j))) ⊗ₒ rest e Y) :=
  (bipro.iso (fun s =>
    ((IsoA.refl (X s)).tensor (tAllSplit Y e)).trans (tAssoc ..).symm)).trans
      ((tRight (rest e Y)).biproIso _).symm

/-- Alias for the splitting when using desk cells. -/
def deskSplit (e : J ⊕ K ≃ I) (X : S → C) (R : Desk C I L) (l : I → L) :
    IsoA (R.block X l)
      ((R.restrict (fun j => e (.inl j))).block X (fun j => l (e (.inl j))) ⊗ₒ rest e (R.cell l)) :=
  split e X (R.cell l)

structure Law [Abel C]
    (X : S → C) (e f : J ⊕ K ≃ I) (p : S → Perm I) (q : S → Perm J) : Prop where
  has_inl {M : Ac.{0}} [Abel M] {W : Backstage C M} :
    W.Good → ∀ {Y : I → C} (D : ∀ i, W.Lift (Y i)) (j : J),
    (blockLift X p D (f (.inl j))).Has
      ((blockLift X q (fun j => D (e (.inl j))) j).padRight (rest e Y))
      (split e X Y)
  has_inr {M : Ac.{0}} [Abel M] {W : Backstage C M} :
    W.Good → ∀ {Y : I → C} (D : ∀ i, W.Lift (Y i)) (k : K),
    (blockLift X p D (f (.inr k))).Has
      (pieceLift (box X (fun j => Y (e (.inl j)))) (fun k => D (e (.inr k))) k)
      (split e X Y)
  cut [LinearOrder I] [LinearOrder J] [LinearOrder K] {L : Type} [LinearOrder L] [Finite L]
      (hl : StrictMono fun j => e (.inl j)) (hr : StrictMono fun k => e (.inr k))
      (R : Desk C I L) (hR : R.Ready) (l : I → L) (U : Sb (bipro X)) :
    (deskSplit e X R l).hom.push (R.cut p l U) =
      (tRight (rest e (R.cell l))).sub
        ((R.restrict (fun j => e (.inl j))).cut q (fun j => l (e (.inl j))) U)

class Available : Prop where
  law : ∀ {C : Ac.{0}} [Tensor C] [Abel C] [TensorExact C]
      {I J K S : Type} [Finite I] [Finite J] [Finite K] [Finite S]
      (X : S → C) {e f : J ⊕ K ≃ I} {p : S → Perm I} {q : S → Perm J},
    (∀ s, Factors e f (p s) (q s)) → Law X e f p q

end OAI.NumberTheory.Langlands.Recording.Spectator
