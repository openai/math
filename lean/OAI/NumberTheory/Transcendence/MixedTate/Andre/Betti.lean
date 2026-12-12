module

public import Mathlib.LinearAlgebra.Dual.Lemmas

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XBetti
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lattice
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH

/-!
# Betti bases attached to lattice markings
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Module

namespace OAI.NumberTheory.Transcendence.AGp.Mark

open Betti

variable {S : Scheme.{0}} {A : AGp S} {s : S.pt ℂ} [ExpTheory]
  {n : Type} [Fintype n]

/-- Basis of H¹ dual to a lattice marking. -/
def bettiPt (m : A.Mark s n) (av : A.AbVar) (R : Type) [CommRing R] [Algebra ℚ R] :
    Basis n R (cohom R (A.pt s) 1) :=
  have := av.connected s
  Basis.ofRepr (LinearEquiv.trans
    { ((A.hBettiQ s).trans (m.basisRat.constr ℚ).symm) with
      map_smul' := by
        intro c x
        funext i
        change A.hBettiQ s (c • x) (m.basisRat i) = c • _
        rw [hBettiQ_smul, LinearMap.smul_apply]
        rfl }
    (Finsupp.linearEquivFunOnFinite ..).symm)

/-- Same basis, typed for pullback on schemes. -/
def bettiAlg (m : A.Mark s n) (av : A.AbVar) (R : Type) [CommRing R] [Algebra ℚ R] :
    Basis n R (cohom R (A.alg.pt s) 1) :=
  m.bettiPt av R

variable (m : A.Mark s n) (av : A.AbVar) (R : Type) [CommRing R] [Algebra ℚ R]

lemma bettiPt_repr [PreconnectedSpace (A.pt s)] (x) (j : n) :
    (m.bettiPt av R).repr x j = A.hBettiQ s x (m.basisRat j) := rfl

lemma extendH_bettiPt (i : n) :
    extendH ℚ R _ 1 (m.bettiPt av ℚ i) = m.bettiPt av R i := by
  classical
  have := av.connected s
  apply (m.bettiPt av R).repr.injective
  ext j
  rw [bettiPt_repr, extendH_apply, hBettiQ_post, ← bettiPt_repr m av]
  by_cases h : i = j <;> simp [h]

lemma extendH_bettiAlg (i : n) :
    extendH ℚ R _ 1 (m.bettiAlg av ℚ i) = m.bettiAlg av R i :=
  m.extendH_bettiPt av R i

lemma exists_bettiPt (av : A.AbVar) (b : Basis n ℚ (cohom ℚ (A.pt s) 1)) :
    ∃ m : A.Mark s n, m.bettiPt av ℚ = b := by
  classical
  have := av.connected s
  let d : Basis n ℚ (Dual ℚ (A.latticeQ s)) := b.map (A.hBettiQ s)
  let e := Module.evalEquiv ℚ (A.latticeQ s)
  let m := av.markQ (d.dualBasis.map e.symm)
  refine ⟨m, ?_⟩
  ext i
  apply (m.bettiPt av ℚ).repr.injective
  ext j
  rw [Basis.repr_self, bettiPt_repr, Finsupp.single_apply]
  change _ = e (m.basisRat j) (d i)
  rw [av.markQ_basisRat, Basis.map_apply, e.apply_symm_apply, d.dualBasis_apply, d.repr_self]
  exact (Finsupp.single_apply ..).symm

lemma hBettiQ_bettiPt [PreconnectedSpace (A.pt s)] (i : n) (x) :
    A.hBettiQ s (m.bettiPt av R i) x = algebraMap ℚ R (m.rat.symm x i) := by
  classical
  rw [← basisRat_repr, ← m.basisRat.sum_repr x]
  simp_rw [map_sum, map_smul, ← bettiPt_repr m av, Basis.repr_self]
  simp [Finsupp.single_apply, Algebra.smul_def]

variable {m} {B : AGp S} {n' : Type} [Fintype n']

lemma Rep.toMatrix_pull [DecidableEq n'] (av' : B.AbVar) {m' : B.Mark s n'} {f : A ⟶ B}
    {P} (h : m.Rep m' (f.d s) P) :
    LinearMap.toMatrix (m'.bettiAlg av' R) (m.bettiAlg av R)
      (pullH R (f.alg.an s) 1) = (P.map (algebraMap ℚ R))ᵀ := by
  classical
  have := av.connected s
  have := av'.connected s
  let φ : C(A.pt s, B.pt s) := ⟨_, continuous_pt f s⟩
  have e : f.alg.an s = φ := ContinuousMap.ext (fun _ => alg_pt _ _)
  rw [e]
  change LinearMap.toMatrix (m'.bettiPt av' R) (m.bettiPt av R) (pullH R φ 1) = _
  ext i j
  rw [LinearMap.toMatrix_apply, bettiPt_repr]
  refine (hBettiQ_pull_pt f (m'.bettiPt av' R j) (m.basisRat i)).trans ?_
  rw [hBettiQ_bettiPt]
  rw [← rat_single]
  have hq (v) : f.dQ s (m.rat v) = m'.rat (P *ᵥ v) := Subtype.ext (h.rat v)
  simp [hq]

end OAI.NumberTheory.Transcendence.AGp.Mark
