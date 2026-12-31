module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Stamp

/-!
# Pulling a realization along the coefficients functor of a stamp
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory DG

variable {ι : Type} {U : Studio ι}

def matchBack {T A : Type} [SmallCategory T] [SmallCategory A] {G : Graph}
    {R R' : Roll G T A} (a : R.Match R') (live : ∀ {i t}, R.live i t → R'.live i t) :
    R'.Match R where
  live := live
  iso i t h := (a.iso i t (live h)).symm
  test i t u f l r := by
    rw [← cancel_epi (a.iso i t (live l)).hom]
    simp [← a.test_assoc i f (live l) (live r)]
  edge e t l r := by
    rw [← cancel_epi (a.iso _ t (live l)).hom]
    simp [← a.edge_assoc e t (live l) (live r)]

namespace Stamp

abbrev pull (s : Stamp U) (Y : Mint s.heart) : Mint U.heart :=
  ⟨Y.metal, s.ink.seq Y.lift⟩

variable {s : Stamp U}

theorem Good.pull (h : s.Good 1) {Y : Mint s.heart} (y : Y.Good 1) :
    (s.pull Y).Good 1 := by
  refine ⟨y.metal, fun _ _ _ _ _ l => y.exact (h.exact l), y.pos, fun x => ?_⟩
  exact (y.mass (s.ink x)).trans (by rw [h.mass, one_mul])

def pullMatch (h : s.Good 1) (a : s.Matches) (Y : Mint s.heart) :
    ((s.roll.post Y.up).pre s.inc).Match (U.roll.post (s.pull Y).up) :=
  (matchBack a (fun l => h.live l)).post Y.up

end Stamp

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
