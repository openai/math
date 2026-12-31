module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Comparing bundles through reversal

A turn is an identification allowing calculations in one direction.
Three shapes are particularly useful in wiring: straight (tape and
reversed tape), pair (tensor pair of such), back (jet object and the
corresponding pin object).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {r : Reversal R S} {A B C : R.Bundle} {X Y Z : S.Bundle}

structure Turn (r : Reversal R S) (A : R.Bundle) (X : S.Bundle) where
  iso : IsoA X.obj (r.bundle A).obj

namespace Turn

def straight (r : Reversal R S) (A) : Turn r A (r.bundle A) := ⟨.refl _⟩

def pair (r : Reversal R S) (A B : R.Bundle) :
    Turn r (A.tensor B) ((r.bundle A).tensor (r.bundle B)) :=
  ⟨r.mulBundle A B⟩

def back (r : Reversal R S) (X : S.Bundle) : Turn r (r.symm.bundle X) X :=
  ⟨r.symm.bounceBundle X⟩

variable (a : Turn r A X) (b : Turn r B Y) (c : Turn r C Z)

include a in
lemma deg : X.deg = -A.deg := (S.deg_iso a.iso).trans (r.deg_bundle A)

include a in
lemma rank : X.rank = A.rank := by
  rw [← r.rank_bundle A, Bundle.rank_eq_rk, Bundle.rank_eq_rk]
  exact S.rk_iso a.iso

def mor (f : Mor A.obj B.obj) : Mor Y.obj X.obj :=
  b.iso.hom ≫ₐ r.map A B f ≫ₐ a.iso.inv

lemma mor_seq (f : Mor A.obj B.obj) (g : Mor B.obj C.obj) :
    a.mor c (f ≫ₐ g) = b.mor c g ≫ₐ a.mor b f := by
  simp [mor, r.map_seq A B C f g]

lemma mor_injective : Function.Injective (a.mor b) := by
  intro _ _ h
  exact r.map_injective A B (a.iso.inv_monic.cancel.mp (b.iso.hom_epic.cancel.mp h))

lemma mor_surjective : Function.Surjective (a.mor b) := by
  intro k
  obtain ⟨f,hf⟩ := r.map_surjective A B (b.iso.inv ≫ₐ k ≫ₐ a.iso.hom)
  exact ⟨f, by simp [mor, hf]⟩

def lift (k : Mor Y.obj X.obj) : Mor A.obj B.obj :=
  (a.mor_surjective b k).choose

lemma mor_lift (k : Mor Y.obj X.obj) : a.mor b (a.lift b k) = k :=
  (a.mor_surjective b k).choose_spec

lemma mor_straight (f : Mor A.obj B.obj) :
    (straight r A).mor (straight r B) f = r.map A B f := by simp [mor, straight]

lemma mor_pair {A' B' : R.Bundle} (f : Mor A.obj A'.obj) (g : Mor B.obj B'.obj) :
    (pair r A B).mor (pair r A' B') (f ⊗ₐ g) = r.map A A' f ⊗ₐ r.map B B' g := by
  unfold pair mor
  rw [← Mor.seq_assoc, ← r.mulBundle_nat A B A' B', Mor.seq_assoc,
    IsoA.hom_inv, Mor.seq_aid]

def gen : IsoA X.gen (r.g A.gen) :=
  X.mapIso (r.bundle A) a.iso

def cut (D : A.Cut) : X.Cut :=
  a.gen.hom.pull (r.cut D)

lemma mor_gen (f : Mor A.obj B.obj) :
    Y.map X (a.mor b f) = b.gen.hom ≫ₐ r.g.map (A.map B f) ≫ₐ a.gen.inv := by
  rw [mor, Y.map_seq (r.bundle B), (r.bundle B).map_seq (r.bundle A), r.map_map]
  rfl

lemma cut_pull (f : Mor A.obj B.obj) (D : B.Cut) :
    a.cut ((A.map B f).pull D) = (Y.map X (a.mor b f)).push (b.cut D) := by
  rw [cut, r.cut_pull, cut, mor_gen, Mor.seq_push, Mor.seq_push,
    b.gen.hom_epic.push_pull, a.gen.pull_eq_push]

lemma cut_push (f : Mor A.obj B.obj) (D : A.Cut) :
    b.cut ((A.map B f).push D) = (Y.map X (a.mor b f)).pull (a.cut D) := by
  rw [cut, r.cut_push, cut, mor_gen, Mor.seq_pull, Mor.seq_pull,
    ← Mor.seq_pull a.gen.inv, IsoA.inv_hom, Mor.aid_pull]

lemma cut_le {D E : A.Cut} : a.cut D ≤ a.cut E ↔ E ≤ D := by
  rw [cut, cut, a.gen.hom_epic.pull_le_pull, r.cut_le_cut]

lemma cut_injective : Function.Injective a.cut := fun _ _ h =>
  le_antisymm (a.cut_le.mp h.ge) (a.cut_le.mp h.le)

lemma cut_sup (D E : A.Cut) : a.cut (D ⊔ E) = a.cut D ⊓ a.cut E := by
  rw [cut, r.cut_sup, Mor.pull_inf]
  rfl

lemma rk_cut (D : A.Cut) : rk (a.cut D) = A.rank - rk D := by
  rw [cut, a.gen.pull_eq_push]
  refine ((len S.G).sb_push_monic a.gen.inv_monic _).trans ?_
  have h := r.rk_cut D
  simp at h
  exact h

lemma monic_iff (f : Mor A.obj B.obj) :
    (A.map B f).Monic ↔ (Y.map X (a.mor b f)).Epic := by
  have ha : a.cut ⊥ = ⊤ := by simp [cut, r.cut_bot]
  have hb : b.cut ⊥ = ⊤ := by simp [cut, r.cut_bot]
  rw [Mor.monic_iff_ker, ← Mor.pull_bot, ← a.cut_injective.eq_iff,
    a.cut_pull b, ha, hb, Mor.push_top, Mor.epic_iff_range]

lemma cut_straight (D : A.Cut) : (straight r A).cut D = r.cut D := by
  simp [cut, gen, straight]

private lemma pair_hom : (pair r A B).gen.hom = (r.mul A.gen B.gen).hom :=
  r.map_mulBundle_hom A B

lemma cut_pair_left (D : A.Cut) :
    (pair r A B).cut ((tRight B.gen).sub D) =
      (tRight (r.g B.gen)).sub (r.cut D) := by
  rw [cut, pair_hom]
  change Mor.pull _ (r.cut ((Sb.pair A.gen B.gen).left D)) = _
  rw [r.cut_left D, (r.mul ..).hom_monic.pull_push]
  rfl

lemma cut_pair_right (D : B.Cut) :
    (pair r A B).cut ((tLeft A.gen).sub D) =
      (tLeft (r.g A.gen)).sub (r.cut D) := by
  rw [cut, pair_hom]
  change Mor.pull _ (r.cut ((Sb.pair A.gen B.gen).right D)) = _
  rw [r.cut_right D, (r.mul ..).hom_monic.pull_push]
  rfl

lemma mor_pair_fst (f : Mor A.obj C.obj) :
    (pair r A B).mor (pair r C B) (f ▷ₐ B.obj) =
      r.map A C f ▷ₐ (r.bundle B).obj := by
  rw [mor_pair, r.map_aid]

lemma mor_pair_snd (f : Mor B.obj C.obj) :
    (pair r A B).mor (pair r A C) (A.obj ◁ₐ f) =
      (r.bundle A).obj ◁ₐ r.map B C f := by
  rw [mor_pair, r.map_aid]

end Turn

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
