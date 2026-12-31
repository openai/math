module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cost

/-!
# Maps of piles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) {X Y Z : N}

variable {ι : Type} {V W : ι → N}

lemma piled_top (P : BiproData V) : G.Piled P (fun _ => ⊤) ⊤ :=
  ⟨fun _ => le_top, fun _ => le_top⟩

lemma piled_bot (P : BiproData V) : G.Piled P (fun _ => ⊥) ⊥ :=
  ⟨fun _ => (G.map_bot _).le, fun _ => (G.map_bot _).le⟩

variable {G}

lemma Piled.map {P : BiproData V} {Q : BiproData W}
    {a : ∀ i, G.Cut (V i)} {A : G.Cut P.obj} (h : G.Piled P a A)
    (f : Mor P.obj Q.obj) (g : ∀ i, Mor (V i) (W i))
    (hi : ∀ i, P.incl i ≫ₐ f = g i ≫ₐ Q.incl i)
    (hp : ∀ i, f ≫ₐ Q.proj i = P.proj i ≫ₐ g i) :
    G.Piled Q (fun i => G.map (g i) (a i)) (G.map f A) where
  incl i := by
    rw [Leads, ← G.map_seq, ← hi, G.map_seq]
    exact G.map_mono _ (h.incl i)
  proj i := by
    rw [Leads, ← G.map_seq, hp, G.map_seq]
    exact G.map_mono _ (h.proj i)

lemma Piled.comap {P : BiproData V} {Q : BiproData W}
    {a : ∀ i, G.Cut (W i)} {A : G.Cut Q.obj} (h : G.Piled Q a A)
    (f : Mor P.obj Q.obj) (g : ∀ i, Mor (V i) (W i))
    (hi : ∀ i, P.incl i ≫ₐ f = g i ≫ₐ Q.incl i)
    (hp : ∀ i, f ≫ₐ Q.proj i = P.proj i ≫ₐ g i) :
    G.Piled P (fun i => G.comap (g i) (a i)) (G.comap f A) where
  incl i := by
    rw [Leads, ← G.map_le, ← G.map_seq, hi]
    exact (G.comap_leads ..).seq (h.incl i)
  proj i := by
    rw [Leads, ← G.map_le, ← G.map_seq, ← hp]
    exact (G.comap_leads ..).seq (h.proj i)

variable (G)

lemma size_le_proj [Fintype ι] (P : BiproData V) (A : G.Cut P.obj) :
    G.size A ≤ ∑ i, G.size (G.map (P.proj i) A) := by
  rw [← (G.piled P (fun i => G.map (P.proj i) A)).size]
  apply G.size_mono
  conv_lhs => rw [← G.map_aid A]
  exact (G.piled ..).tgt.mpr (fun i => by rw [Mor.aid_seq]; exact le_rfl)

variable [Finite ι]

/-- Pack of trims. -/
def stackCut {E : N} (a : ∀ i, G.Cut (V i ⊗ₒ E)) : G.Cut (bipro V ⊗ₒ E) :=
  G.pile ((tRight E).mapBipro (biproData V)) a

lemma stackCut_piled {E : N} (a : ∀ i, G.Cut (V i ⊗ₒ E)) :
    G.Piled ((tRight E).mapBipro (biproData V)) a (G.stackCut a) :=
  G.piled ..

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
