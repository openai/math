module

public import OAI.NumberTheory.Transcendence.Geo.Betti.PairCross
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelExtCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubH
public import OAI.NumberTheory.Transcendence.Geo.An.SFT

/-!
# Comparing pairs under homeomorphisms

In particular, to compare analytic pairs in a product with
corresponding pairs in the product of topological spaces.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.Betti

open Set Function Topology

variable {D X E Y D' X' E' Y' : Type}
  [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace D'] [TopologicalSpace X'] [TopologicalSpace E'] [TopologicalSpace Y']

structure RelHomeo (a : C(D, X)) (b : C(E, Y)) where
  amb : X ≃ₜ Y
  sub : D ≃ₜ E
  sq : (amb : C(X, Y)).comp a = b.comp sub

variable {a : C(D, X)} {b : C(E, Y)} {a' : C(D', X')} {b' : C(E', Y')}
  (R : Type) [CommRing R] {i : ℤ}

lemma relPullH_congr {f f' : C(X, Y)} {g g' : C(D, E)} (w w')
    (hb : Injective b) (he : f = f') (x : relCohom R b i) :
    relPullH R a b f g w i x = relPullH R a b f' g' w' i x := by
  subst f'
  obtain rfl : g = g' :=
    ContinuousMap.ext fun z => hb (DFunLike.congr_fun (w.symm.trans w') z)
  rfl

namespace RelHomeo

variable (e : RelHomeo a b)

def pull (e : RelHomeo a b) (R : Type) [CommRing R] (i : ℤ) :
    relCohom R b i ≃ₗ[R] relCohom R a i :=
  LinearEquiv.ofBijective _ (relPullH_bijective R _ _ _ _ e.sq
    (pull_qiso_equiv e.amb.toHomotopyEquiv) (pull_qiso_equiv e.sub.toHomotopyEquiv) i)

lemma pull_apply (x) :
    e.pull R i x = relPullH R a b _ _ e.sq i x := rfl

lemma relPullH_pull (e' : RelHomeo a' b') (hb : Injective b')
    {f : C(X, X')} {g : C(D, D')} (w)
    {u : C(Y, Y')} {v : C(E, E')} (h)
    (sq : (e'.amb : C(X', Y')).comp f = u.comp e.amb)
    (x : relCohom R b' i) :
    relPullH R a a' f g w i (e'.pull R i x) =
      e.pull R i (relPullH R b b' u v h i x) := by
  rw [pull_apply, pull_apply, relPullH_comp_apply, relPullH_comp_apply]
  exact relPullH_congr _ _ _ hb sq _

def toSet (e : X ≃ₜ Y) (s : Set Y) (ha : IsEmbedding a) (he : range a = e ⁻¹' s) :
    RelHomeo a (subVal s) where
  amb := e
  sub := ((e.isEmbedding.comp ha).codRestrict s (fun x =>
    he.le (mem_range_self x))).toHomeomorphOfSurjective (by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := he.ge (show e.symm y ∈ e ⁻¹' s from by simpa)
      exact ⟨x, Subtype.ext (e.eq_symm_apply.mp hx)⟩)
  sq := rfl

end RelHomeo
end OAI.NumberTheory.Transcendence.Betti

namespace OAI.NumberTheory.Transcendence.Cell

open Betti SFT

variable {S : Scheme.{0}} {U D X : SFT S}
  (s : S.pt ℂ) {i j n : ℤ}

def relProdHomeo (s : S.pt ℂ) (U : SFT S) (a : D ⟶ X) :
    RelHomeo ((SFT.prodMap (𝟙 U) a).an s)
      ((ContinuousMap.id (U.pt s)).prodMap (a.an s)) where
  amb := prodPtHomeo U X s
  sub := prodPtHomeo U D s
  sq := by
    refine ContinuousMap.ext fun x => Prod.ext ?_ ?_
    · have h := an_comm s (prodMap_fst (𝟙 U) a)
      rw [id_an] at h
      exact DFunLike.congr_fun h x
    · exact DFunLike.congr_fun (an_comm s (prodMap_snd (𝟙 U) a)) x

def pairRightTop (s : S.pt ℂ) (R : Type) [CommRing R] (n : ℤ) (U : SFT S) (a : D ⟶ X) :
    (single U ⊗ pair a).HB s R n ≃ₗ[R]
      relCohom R ((ContinuousMap.id (U.pt s)).prodMap (a.an s)) n :=
  pairRightB s R n U a ≪≫ₗ ((relProdHomeo s U a).pull R n).symm

variable (R : Type) [CommRing R] {a : D ⟶ X}

set_option backward.isDefEq.respectTransparency false in
lemma pairRightTop_crossB (h : i+j=n)
    (x : (single U).HB s R i) (y : (pair a).HB s R j) :
    pairRightTop s R n U a (crossB s R h x y) =
      relExtCupRightH h (singleB s R i U x) (pairB s R j a y) := by
  rw [pairRightTop, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
    pairRightB_crossB, extCupBRight_apply, RelHomeo.pull_apply,
    relExtCupRightH_eq, relPullH_relCupRightH, relPullH_comp_apply, ← pullH_comp_apply]
  rfl

section
variable {D' X' : SFT S} {a' : D' ⟶ X'}
  {T A T' A' : Type} [TopologicalSpace T] [TopologicalSpace A]
  [TopologicalSpace T'] [TopologicalSpace A'] {b : C(A, T)} {b' : C(A', T')}

/-- Comparison from topological relative cohomology to Betti cohomology of a pair-cell. -/
def relB (s : S.pt ℂ) (R : Type) [CommRing R] (e : RelHomeo (a.an s) b) (n : ℤ) :
    relCohom R b n ≃ₗ[R] (pair a).HB s R n :=
  e.pull R n ≪≫ₗ (pairB s R n a).symm

lemma pairB_relB (e : RelHomeo (a.an s) b) (x) :
    pairB s R n a (relB s R e n x) = e.pull R n x :=
  (pairB s R n a).apply_symm_apply _

lemma pullB_relB (e : RelHomeo (a.an s) b) (e' : RelHomeo (a'.an s) b')
    (hb : Function.Injective b') {f : X ⟶ X'} {g : D ⟶ D'} (w)
    {u : C(T, T')} {v : C(A, A')} (h)
    (sq : (e'.amb : C(_, _)).comp (f.an s) = u.comp e.amb)
    (x : relCohom R b' n) :
    pullB s R n (pairMap a a' g f w) (relB s R e' n x) =
      relB s R e n (relPullH R b b' u v h n x) := by
  apply (pairB s R n a).injective
  rw [pairB_pullB, pairB_relB, pairB_relB]
  exact RelHomeo.relPullH_pull _ _ _ hb _ _ sq x

end

lemma pairRightTop_symm (x) :
    (pairRightTop s R n U a).symm x =
      pullB s R n (tensorSinglePairIso (prodFunctor S) U a).hom
        (relB s R (relProdHomeo s U a) n x) := rfl

end OAI.NumberTheory.Transcendence.Cell
