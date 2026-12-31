module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Button
public import OAI.NumberTheory.Langlands.Recording.Tests
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Volume
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Soundproof
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor

/-! # Three quizzes suffice -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable {X B : D} {K J : Type}


open Recording

abbrev Three := Option Bool

namespace MixScore

variable {T Z N Y U : D}

/-- Badness of input x,y for a relation that lives in a subobject and has one test. -/
def quiz (q : Mor T Y) (g : Mor (bip T T) N) : Three → Quiz T
  | some false, _, x, _ => (len D).rk (x ≫ₐ q)
  | some true, _, _, y => (len D).rk (y ≫ₐ q)
  | none, _, x, y => (len D).rk (bip.lift x y ≫ₐ g)

/-- Pair inclusion. -/
def pair (z : Mor Z T) : Mor (bip Z Z) (bip T T) :=
  bip.lift (bip.fst ≫ₐ z) (bip.snd ≫ₐ z)

variable {q : Mor T Y} {g : Mor (bip T T) N} {z : Mor Z T}
variable {k : Mor (bip Z Z) X}

structure Accurate (q : Mor T Y) (g : Mor (bip T T) N)
    (z : Mor Z T) (k : Mor (bip Z Z) X) (δ : ℝ) : Prop where
  ok : z ≫ₐ q = 0
  exact : len D T ≤ (len D).rk z + (len D).rk q
  visual (U : D) (f : Mor U (bip Z Z)) :
    |(len D).rk (f ≫ₐ k) - (len D).rk (f ≫ₐ pair z ≫ₐ g)| ≤ δ


variable {δ ε : ℝ}

omit [Tensor D] in
private lemma nk (a : Mor U (bip T T)) : (len D).rk a ≤
    (len D).rk (a ≫ₐ bip.fst) + (len D).rk (a ≫ₐ bip.snd) := by
  have e : a = ((a ≫ₐ bip.fst) ≫ₐ bip.inl) + ((a ≫ₐ bip.snd) ≫ₐ bip.inr) := by
    apply bip.ext_in <;> simp [Mor.add_seq,Mor.seq_assoc]
  conv_lhs => rw [e]
  exact ((len D).rk_add_le ..).trans
    (add_le_add ((len D).rk_seq_le_left ..) ((len D).rk_seq_le_left ..))

variable [Flex D]

private lemma valid (a : Accurate q g z k δ) (nn : 0 ≤ δ)
    (x y : Mor U T) (le : (bip.lift x y).range ≤ (pair z).push k.ker)
    (j) : quiz q g j U x y ≤ δ := by
  obtain ⟨w,e⟩ := Soundproof.lift (k.ker.incl ≫ₐ pair z) (bip.lift x y) (by
    rwa [Mor.range_seq,Sb.range_incl])
  let f := w ≫ₐ k.ker.incl
  have i : f ≫ₐ pair z = bip.lift x y := by rwa [show f = _ from rfl,Mor.seq_assoc]
  have jz : f ≫ₐ k = 0 := by
    rw [show f = w ≫ₐ k.ker.incl from rfl,Mor.seq_assoc,
      show k.ker.incl ≫ₐ k = 0 by rw [←Mor.range_le_ker_iff,Sb.range_incl],Mor.seq_zero]
  match j with
  | none =>
    have v := (abs_sub_le_iff.mp (a.visual U f)).2
    rwa [←Mor.seq_assoc,i,jz,(len D).rk_zero,sub_zero] at v
  | some false =>
    rw [quiz,←bip.lift_fst x y,←i]
    simpa [pair,Mor.seq_assoc,a.ok] using nn
  | some true =>
    rw [quiz,←bip.lift_snd x y,←i]
    simpa [pair,Mor.seq_assoc,a.ok] using nn

private lemma patch (a : Accurate q g z k δ)
    (x : Mor U T) (h : (len D).rk (x ≫ₐ q) ≤ ε) :
    ∃ u : Mor U Z, (len D).rk (x - (u ≫ₐ z)) ≤ ε := by
  obtain ⟨w,k⟩ := Soundproof.fix a.ok (δ := 0) (by rw [add_zero];exact a.exact) x
  rw [add_zero] at k
  refine ⟨-w,?_⟩
  rw [Mor.neg_seq,sub_neg_eq_add]
  exact k.trans h

private lemma bad (a : Accurate q g z k δ)
    (x y : Mor U T) (h : ∀ j, quiz q g j U x y ≤ ε) :
    (len D).rk (bip.lift x y ≫ₐ ((pair z).push k.ker).proj) ≤ δ+5*ε := by
  obtain ⟨u,hu⟩ := patch a x (h (some false))
  obtain ⟨v,hv⟩ := patch a y (h (some true))
  let b := bip.lift x y
  let f := bip.lift u v
  let w := f ≫ₐ pair z
  have cheap : (len D).rk (b - w) ≤ ε + ε := by
    refine (nk _).trans (add_le_add ?_ ?_)
    · simpa [Mor.sub_seq,w,f,b,pair,Mor.seq_assoc]
    · simpa [Mor.sub_seq,w,f,b,pair,Mor.seq_assoc]
  have near {Y} (j : Mor (bip T T) Y) :
      |(len D).rk (b ≫ₐ j) - (len D).rk (w ≫ₐ j)| ≤ ε+ε := by
    refine (Volume.abs_diff ..).trans ?_
    rw [← Mor.sub_seq]
    exact ((len D).rk_seq_le_left ..).trans cheap
  let p := ((pair z).push k.ker).proj
  have low : (len D).rk (w ≫ₐ p) ≤ (len D).rk (f ≫ₐ k) := by
    unfold w p
    apply (len D).rk_le_of_ker_le
    rw [Mor.seq_assoc,Mor.ker_seq,Mor.ker_seq,Mor.ker_seq,Sb.ker_proj]
    exact f.pull_mono ((pair z).push_le_iff.mp le_rfl)
  have kg : (len D).rk (b ≫ₐ g) ≤ ε := h none
  have t := (abs_sub_le_iff.mp (a.visual U f)).1
  rw [← Mor.seq_assoc] at t
  change (len D).rk (b ≫ₐ p) ≤ _
  linarith only [kg,t,low,(abs_sub_le_iff.mp (near p)).1,(abs_sub_le_iff.mp (near g)).2]

lemma Accurate.right (a : Accurate q g z k δ)
    (dd : 0 ≤ δ) (nn : 0 ≤ ε) :
    RightOn ((pair z).push k.ker) (quiz q g) ε (δ+5*ε) :=
  ⟨fun x y h j => (valid a dd x y h j).trans (by linarith), bad a⟩

end MixScore
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
