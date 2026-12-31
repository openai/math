module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Turn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalWindowCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalMatches
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.ReversalEvalGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Rep.AmpWindow

/-!
# Window calculations through a turn

An `Opposed` pair of windows brackets a reversal, for comparing arrows and
cuts using reduction of the turn. This is the window analogue of
`Turn.mor` and `Turn.cut`. In particular `win_pair` and `slice_pair`
for cylinders. For arrows this follows by spanning a window arrow by
reduced arrows (with epic backward leg), avoiding tensor coherence
calculations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {r : Reversal R S}
  {A B C : R.Bundle} {X Y Z : S.Bundle}

structure Opposed (r : Reversal R S) (v : R.Place) (w : S.Place) (a b c d : ℝ) : Prop where
  reflects : r.Reflects v w
  ad : a + d = 0
  bc : b + c = 0

variable {v : R.Place} {w : S.Place} {a b c d : ℝ}

namespace Turn

variable (x : Turn r A X) (y : Turn r B Y) (z : Turn r C Z)
  (h : Opposed r v w a b c d)

local notation "F" => (v.reduce a b)
local notation "G" => (w.reduce c d)

def winIso : IsoA (G X.obj) (r.tor (F A.obj)) :=
  ((G).iso x.iso).trans (h.reflects.reduceIso h.ad h.bc A)

def win (f : Mor (F A.obj) (F B.obj)) : Mor (G Y.obj) (G X.obj) :=
  (y.winIso h).hom ≫ₐ r.tmap f ≫ₐ (x.winIso h).inv

lemma win_hom (f : Mor (F A.obj) (F B.obj)) :
    x.win y h f ≫ₐ (x.winIso h).hom = (y.winIso h).hom ≫ₐ r.tmap f := by
  simp [win]

lemma win_seq (f : Mor (F A.obj) (F B.obj)) (g : Mor (F B.obj) (F C.obj)) :
    x.win z h (f ≫ₐ g) = y.win z h g ≫ₐ x.win y h f := by
  simp [win, r.tmap_seq]

lemma win_injective : Function.Injective (x.win y h) := by
  intro _ _ he
  exact r.tmap_injective ((x.winIso h).inv_monic.cancel.mp
    ((y.winIso h).hom_epic.cancel.mp he))

lemma win_surjective : Function.Surjective (x.win y h) := by
  intro k
  obtain ⟨f,hf⟩ := r.tmap_surjective ((y.winIso h).inv ≫ₐ k ≫ₐ (x.winIso h).hom)
  exact ⟨f, by simp [win, hf]⟩

lemma win_monic {f : Mor (F A.obj) (F B.obj)} (hf : f.Epic) : (x.win y h f).Monic :=
  (y.winIso h).hom_monic.seq ((r.monic_tmap.mpr hf).seq (x.winIso h).inv_monic)

lemma win_straight_hom (f : Mor (F A.obj) (F B.obj)) :
    (straight r A).win (straight r B) h f ≫ₐ (h.reflects.reduceIso h.ad h.bc A).hom =
      (h.reflects.reduceIso h.ad h.bc B).hom ≫ₐ r.tmap f := by
  simpa [straight, winIso] using (straight r A).win_hom (straight r B) h f

lemma win_reduce (f : Mor A.obj B.obj) :
    x.win y h ((F).map f) = (G).map (x.mor y f) := by
  apply (x.winIso h).hom_monic.cancel.mp
  rw [win_hom]
  simp [winIso, mor]
  rw [← Mor.seq_assoc ((G).map x.iso.inv), ← AF.map_seq, IsoA.inv_hom, AF.map_aid,
    Mor.aid_seq, h.reflects.reduceIso_nat]

private lemma win_pair_reduce (f : Mor B.obj C.obj) :
    (pair r A B).win (pair r A C) h (v.rgtMap A B C ((F).map f)) =
      w.rgtMap (r.bundle A) (r.bundle C) (r.bundle B)
        ((straight r B).win (straight r C) h ((F).map f)) := by
  rw [v.rgtMap_reduce, win_reduce, mor_pair_snd, win_reduce, mor_straight, w.rgtMap_reduce]

lemma win_pair (g : Mor (F B.obj) (F C.obj)) :
    (pair r A B).win (pair r A C) h (v.rgtMap A B C g) =
      w.rgtMap (r.bundle A) (r.bundle C) (r.bundle B)
        ((straight r B).win (straight r C) h g) := by
  obtain ⟨D,f,k,hf,hk⟩ := Rep.span g
  have epi : (v.rgtMap A D B ((F).map f)).Epic := by
    rw [Mor.epic_iff_range, v.rgtMap_range, Mor.epic_iff_range.mp hf, v.rgt_top]
  apply ((pair r A D).win_monic (pair r A B) h epi).cancel.mp
  rw [← win_seq, ← v.rgtMap_seq, hk, win_pair_reduce, win_pair_reduce,
    ← w.rgtMap_seq, ← win_seq, hk]

def slice (D : Sb (F A.obj)) : Sb (G X.obj) :=
  (x.winIso h).hom.pull (r.torCut D)

lemma slice_sup (D E : Sb (F A.obj)) :
    x.slice h (D ⊔ E) = x.slice h D ⊓ x.slice h E := by
  rw [slice, r.torCut_sup, Mor.pull_inf]
  rfl

lemma slice_pull (f : Mor (F A.obj) (F B.obj)) (D : Sb (F B.obj)) :
    x.slice h (f.pull D) = (x.win y h f).push (y.slice h D) := by
  rw [slice, r.torCut_pull, slice, win, Mor.seq_push, Mor.seq_push,
    (y.winIso h).hom_epic.push_pull, (x.winIso h).pull_eq_push]

lemma slice_range (f : Mor (F A.obj) (F B.obj)) :
    y.slice h f.range = (x.win y h f).ker := by
  rw [slice, ← Mor.push_top f, r.torCut_push, r.torCut_top, win, ← Mor.pull_bot, Mor.seq_pull,
    Mor.seq_pull, Mor.pull_bot (x.winIso h).inv, Mor.monic_iff_ker.mp (x.winIso h).inv_monic]

lemma slice_straight (D : Sb (F A.obj)) :
    (straight r A).slice h D = h.reflects.windowCut h.ad h.bc A D := by
  simp [slice, straight, winIso]
  rfl

lemma slice_pair (D : Sb (F B.obj)) :
    (pair r A B).slice h (v.rgt a b A B D) =
      w.rgt c d (r.bundle A) (r.bundle B) (h.reflects.windowCut h.ad h.bc B D) := by
  obtain ⟨C,f,rfl⟩ := v.exists_range_reduce B a b D
  rw [← slice_straight, ← v.rgtMap_range A C B, (pair r A C).slice_range,
    win_pair, w.rgtMap_ker, (straight r C).slice_range]

lemma slice_len {e : v.Eval} {f : w.Eval} (m : h.reflects.Matches e f) (D : Sb (F A.obj)) :
    f.len (x.slice h D).obj = A.rank * width a b - e.len D.obj := by
  let i : IsoA (r.torCut D).obj (x.slice h D).obj :=
    ((r.torCut D).incl_monic.seq (x.winIso h).inv_monic).iso (Sb.incl_monic _)
      (by rw [Sb.range_incl, Mor.range_seq, Sb.range_incl, slice, (x.winIso h).pull_eq_push])
  rw [← f.isState.iso i, m.len_torCut (v.isLocal_reduce ..), e.isState.reduce _ _ A]

end Turn

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
