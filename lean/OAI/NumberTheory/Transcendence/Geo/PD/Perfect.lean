module

public import OAI.NumberTheory.Transcendence.Geo.PD.GraphClass
public import OAI.NumberTheory.Transcendence.Geo.PD.Tensor
import OAI.NumberTheory.Transcendence.Geo.PD.MixedDiag

/-! # Perfectness and gauges -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped TensorProduct

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {D X U : SFT S} {b : D ⟶ X} {j : U ⟶ X} {d : ℕ}

lemma TruePair.of_proper (p : TruePair b j) [IsProper X.π] [Smooth X.π]
    (hd : ∀ x, X.π.rdim x = d) : PDPair b j d :=
  have := p.openImm
  ⟨p, inferInstance, j.smooth_π, fun x => (j.rdim_π x).trans (hd _)⟩

lemma exists_truePair (j : U ⟶ X) [IsOpenImmersion j.hom] :
    ∃ (D : SFT S) (b : D ⟶ X), TruePair b j :=
  ⟨_, _, j.truePair_vanishingIdeal⟩

lemma TruePair.πH_bijective_id (p : TruePair b (𝟙 X))
    (s : S.pt ℂ) (R : Type) [CommRing R] (i : ℤ) :
    Bijective (πH R (b.an s) i) := by
  have h := p.range_an s
  rw [id_an] at h
  have : IsEmpty (D.pt s) := ⟨fun x => h.le (Set.mem_range_self (b.an s x)) ⟨x, rfl⟩⟩
  exact πH_isEmpty ..

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence

open SFT

namespace Cell

variable {i k : ℤ} {d : ℕ}

section

variable {S : Scheme.{0}} {D X U : SFT S} (s : S.pt ℂ) {b : D ⟶ X} {j : U ⟶ X}

lemma pullB_inCone_bijective_id (p : TruePair b (𝟙 X)) (R : Type) [CommRing R] (i : ℤ) :
    Bijective (pullB s R i (inCone (singleMap b))) := by
  have h := (p.πH_bijective_id s R i).comp (pairB s R i b).bijective
  rw [show πH R (b.an s) i ∘ pairB s R i b = singleB s R i X ∘ _ from
    funext (πH_pairB s R b i)] at h
  exact ((singleB s R i X).bijective.of_comp_iff' _).mp h

lemma perfect_diagonalB [AnRegular] [Poincare] [KunB] (R : Type) [Field R]
    (p : PDPair b j d) (h : i+k=2*d) :
    TensorProduct.IsPerfect (kunπB s R _ _ h (diagonalB s R b j d)) :=
  (isInverse_dualPairB s R p h).move_sign.bijective_sliceFirst

lemma castB_relB {T A : Type} [TopologicalSpace T] [TopologicalSpace A] {u : C(A,T)}
    (e : RelHomeo (b.an s) u) (R E : Type) [CommRing R] [CommRing E] [Algebra R E]
    (x : relCohom R u i) :
    (pair b).castB s i R E (relB s R e i x) =
      relB s E e i (relExtendH R E u i x) := by
  apply (pairB s E i b).injective
  rw [pairB_castB, pairB_relB, pairB_relB]
  exact relExtendH_relPullH ..

private lemma castB_pullB {A B : Cell (SFT S)} (f : A ⟶ B) (R E : Type) [CommRing R]
    [CommRing E] [Algebra R E] (x) :
    A.castB s i R E (pullB s R i f x) = pullB s E i f (B.castB s i R E x) :=
  postS_pullS _ _ (algebraMap R E).toAddMonoidHom f x

lemma castB_diagonalB [AnRegular] [Poincare] (p : PDPair b j d)
    (R E : Type) [CommRing R] [CommRing E] [Algebra R E] :
    (single U ⊗ pair b).castB s (2*d) R E (diagonalB s R b j d) = diagonalB s E b j d := by
  rw [diagonalB, diagonalB, pairRightTop_symm, pairRightTop_symm]
  erw [castB_pullB, castB_relB,
    relExtendH_eq, (p.compactPair s).relPostH_diagonalClass]
  rfl

end

variable {K : Type} [Field K] {D X U : SchFT K} (s : K →+* ℂ)
  {b : D ⟶ X} {j : U ⟶ X}

section
variable [AnRegular] [Poincare] [KunB]

lemma perfect_diagTheta_rel [IsProper X.π] [Smooth X.π]
    (hd : ∀ x, X.π.rdim x = d) (p : TruePair b j) (h : i+k=2*d) :
    TensorProduct.IsPerfect (kunPull (diagTheta (Sp.pt s) ℚ d X) (diagRel p) h) := by
  have hp := p.of_proper hd
  rw [kunPull, pullB_diagRel _ _ hd hp]
  exact perfect_diagonalB _ _ hp h

lemma perfect_diagTheta_abs [IsProper X.π] [Smooth X.π]
    (hd : ∀ x, X.π.rdim x = d) (h : i+k=2*d) :
    TensorProduct.IsPerfect (kunPull (diagTheta (Sp.pt s) ℚ d X) (diagAbs X) h) := by
  obtain ⟨D,b,p⟩ := exists_truePair (𝟙 X)
  have hh := (perfect_diagTheta_rel s hd p h).map
    (f := LinearMap.id) bijective_id (pullB_inCone_bijective_id (Sp.pt s) p ℚ k)
  rw [kun_diagRel_abs, singleMap_id, pullB, pullS_id, TensorProduct.map_id] at hh
  exact hh

lemma isDiagonal_diagTheta [HBFinite] [IsProper X.π] [Smooth X.π]
    (hd : ∀ x, X.π.rdim x = d) :
    IsDiagonal (s := s) (diagTheta (Sp.pt s) ℚ d X) where
  swap := swap_diagTheta _ _ _ _ hd
  act g := g.act_diagTheta hd
  abs := perfect_diagTheta_abs s hd
  rel p := perfect_diagTheta_rel s hd p

end

theorem DiagPerfect.assemblyStep [AnRegular] [Poincare] [HBFinite] : DiagPerfect where
  exists_isDiagonal := by
    intro _ K _ s X _ _ d hd
    exact ⟨_, isDiagonal_diagTheta s hd⟩

variable [AnRegular] [Poincare] [HBFinite]

lemma _root_.OAI.NumberTheory.Transcendence.BaseGauge.act_diagonalB {s : K →+* ℂ} (g : BaseGauge s)
    (p : PDPair b j d) :
    let x := diagonalB (Sp.pt s) ℚ b j d
    g.act _ _ (1 ⊗ₜ[ℚ] x) = g.chi ^ d • (1 ⊗ₜ[ℚ] x) := by
  dsimp only
  apply ((single U ⊗ pair b).toBC s (2*d)).injective
  rw [map_smul, ← BaseGauge.actB_toBC, toBC_tmul, one_smul, castB_diagonalB _ p]
  exact g.actB_diagonalB p

lemma isomorphic_duality [KunB] (p : PDPair b j d) (h : i+k=2*d)
    {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    (u : (single U).BBasis s i m) (v : (pair b).BBasis s k n) :
    ((single U).gsys s i u).dual.Isomorphic (((pair b).gsys s k v).tateTwist (GSys.tate s) d) := by
  refine isomorphic_kunPull (fun g => g.act_diagonalB p) (f := 𝟙 _) (h := h) ?_ u v
  rw [kunPull, pullB, pullS_id]
  exact perfect_diagonalB _ ℚ p h

end Cell
end OAI.NumberTheory.Transcendence
