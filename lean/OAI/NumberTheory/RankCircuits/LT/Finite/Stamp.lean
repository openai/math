module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Bfold
public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Amp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type*} [TopologicalSpace X]

lemma push_rotate {p : G → X} (hp : Continuous p) {σ : G → G} (c : Continuous σ)
    (rot : ∀ x y, p (x*y) = p (y * σ x)) (A B : Amp G) :
    (A*B).push p = (B * A.push σ).push p := by
  ext f hf
  rw [push_apply _ hp hf, push_apply _ hp hf,
      mul_apply _ _ (by fun_prop), mul_apply _ _ (by fun_prop),
      A.swap B (by fun_prop)]
  refine congrArg _ (funext fun y => ?_)
  rw [push_apply _ c (by fun_prop)]
  exact congrArg _ (funext fun x => congrArg f (rot x y))

lemma push_cyclic {p : G → X} (hp : Continuous p) (rot : ∀ x y, p (x*y) = p (y*x))
    (A B : Amp G) : (A*B).push p = (B*A).push p := by
  rw [push_rotate hp continuous_id rot, push_id]

end Amp

variable {R : Type*} [CommRing R] (s : R →+* R) (d : ℕ)

def stamp (x : GL2 R) := traceDet (bfold (GL2.map s) d x)

lemma stamp_one (x : GL2 R) : stamp s 1 x = traceDet x := by rw [stamp, bfold_one]

variable [TopologicalSpace R] [IsTopologicalRing R]

@[fun_prop] lemma continuous_stamp (c : Continuous s) : Continuous (stamp s d) := by
  unfold stamp
  fun_prop

lemma stamp_rotate (c : Continuous s) (per : ∀ x, s^[d] x = x)
    (A B : Amp (GL2 R)) :
    (A*B).push (stamp s d) = (B * A.push (GL2.map s)).push (stamp s d) :=
  Amp.push_rotate (continuous_stamp _ _ c) (by fun_prop) (bfold_traceDet_mul s per) A B

end OAI.NumberTheory.RankCircuits.LT
