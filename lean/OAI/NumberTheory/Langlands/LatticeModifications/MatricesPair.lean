module

public import OAI.NumberTheory.Langlands.LatticeModifications.ChainOps
public import OAI.NumberTheory.Langlands.AG.Limits

/-! # Pairs of chains with common endpoints -/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {u v w : List (Step n E)}

variable (p k u) in
/-- Both endpoint maps. -/
def chain.ends : chain p k u ⟶ latSpace p k n E ×ₛ latSpace p k n E :=
  prod.lift (chain.src ..) (chain.tgt ..)

variable (p k u v) in
/-- Pair of chains. -/
def pair : Space k := pb (chain.ends p k u) (chain.ends p k v)

namespace pair

open chain
variable (p k u v) in
def fst : pair p k u v ⟶ chain p k u := pb.fst ..

variable (p k u v) in
def snd : pair p k u v ⟶ chain p k v := pb.snd ..

@[reassoc]
lemma condition : fst p k u v ≫ ends p k u = snd p k u v ≫ ends p k v :=
  pb.condition ..

@[reassoc]
lemma condition_src : fst p k u v ≫ src p k u = snd p k u v ≫ src p k v :=
  condition_assoc prod.fst

@[reassoc]
lemma condition_tgt : fst p k u v ≫ tgt p k u = snd p k u v ≫ tgt p k v :=
  condition_assoc prod.snd

variable (p k u v) in
lemma isPullback : IsPullback (fst p k u v) (snd p k u v) (ends p k u) (ends p k v) :=
  pb.isPullback ..

variable {X : Space k} (a : X ⟶ chain p k u) (b : X ⟶ chain p k v)
  (hs : a ≫ src .. = b ≫ src ..) (ht : a ≫ tgt .. = b ≫ tgt ..)

lemma hom_ext {f g : X ⟶ pair p k u v} (h₁ : f ≫ fst .. = g ≫ fst ..)
    (h₂ : f ≫ snd .. = g ≫ snd ..) : f = g := pb.hom_ext h₁ h₂

include hs ht in
def lift : X ⟶ pair p k u v := pb.lift a b (prod.hom_ext hs ht)

@[reassoc (attr := simp)]
lemma lift_fst : lift a b hs ht ≫ fst .. = a := rfl

@[reassoc (attr := simp)]
lemma lift_snd : lift a b hs ht ≫ snd .. = b := rfl

variable (p k u v) in
def swap : pair p k u v ⟶ pair p k v u := pb.lift _ _ condition.symm

@[reassoc (attr := simp)] lemma swap_fst : swap p k u v ≫ fst .. = snd .. := rfl
@[reassoc (attr := simp)] lemma swap_snd : swap p k u v ≫ snd .. = fst .. := rfl

instance : IsIso (swap p k u v) := ⟨swap p k v u, rfl, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.pair
