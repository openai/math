module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Scaffold
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Ratchet
public import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
public import OAI.NumberTheory.Langlands.AG.GD.Tooth

/-! A bivariant operation comparing the calibrations at both ends of a suffix. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space uBranch
open scoped Stroke

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

section
variable (p k) (u v : List (Step n E))
    [BM (Space k)] [Biv (Space k)] [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

def march : Stroke (latSpace p k n E) (chain p k u) :=
  ⟨_,(chain.orient_strong ..).rep,chain.orient ..⟩

lemma march_strong : (march p k u).Strong := ⟨_,chain.orient_strong ..⟩

lemma march_append : march p k u ⨟ (march p k v).base (chain.isPullback ..).flip =
    march p k (u++v) :=
  Stroke.ext rfl (chain.orient_append ..).symm

lemma rev_pb :
    IsPullback (chain.rev p k u) (chain.tgt ..) (march p k (Step.dual u)).f (𝟙 _) :=
  .of_horiz_isIso ⟨rfl⟩

def retreat : Stroke (latSpace p k n E) (chain p k u) :=
  (march p k (Step.dual u)).base (rev_pb ..)

lemma retreat_strong : (retreat p k u).Strong := (march_strong ..).base _

end

namespace Ratchet

variable {v : List (Step n E)} {l m : ℕ} (r : Ratchet p k v l m)
variable [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
    [Finite E]

def head := r.low.tooth (march p k v) (spin p k n E m) rfl
def tail := r.high.tooth (retreat p k v) (spin p k n E l) rfl

lemma bite_low :
    (spin p k n E m).Copy ((march p k v).east _).f r.low.map.arr
      ((march p k v).west _ ⨟ r.head) :=
  r.low.bite _ (march_strong ..)

lemma bite_high :
    (spin p k n E l).Copy ((retreat p k v).east _).f r.high.map.arr
      ((retreat p k v).west _ ⨟ r.tail) :=
  r.high.bite _ (retreat_strong ..)

lemma click_ends : r.click ≫ r.head.f = r.tail.f :=
  prod.hom_ext rfl (Space.hom_ext fun _ x => tgt_click x)

def key : Stroke r.low.gd.arr r.high.gd.arr :=
  ((march p k v).west _ ⨟ r.head).quotient ((march p k v).west _ ⨟ r.tail) (g := r.click)
    (congrArg (· ≫ ((march p k v).west _).f) r.click_ends)

lemma turn : r.head ⨟ r.key = r.tail := by
  apply ((march_strong p k v).west (chain ..)).cancel
  · exact r.click_ends
  erw [← Stroke.assoc]
  exact ((spin_strong ..).copy r.bite_low).quot ..

lemma comb_low [JetAcyclic p k n E] :
    (spin p k n E m).Copy ((march p k v).west _).f r.low.map.arr
      ((march p k v).east _ ⨟ r.head) :=
  r.low.comb (w := march p k v) (z := spin p k n E m) rfl (march_strong ..)
    (JetAcyclic.acyclic (p := p) (k := k) (n := n) (E := E) r.pos).src

end OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Ratchet
