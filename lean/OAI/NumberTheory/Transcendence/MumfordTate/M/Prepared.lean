module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.WalkBasis
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkIsBeacon

/-!
# Betti preparation

`Prepared` is the compatibility of a valid probe with actual marked
Betti cohomology, including an integral lattice. Recall that on
integral Betti classes, coordinates ignore torsion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Setup

open AlgebraicGeometry Betti Curves Module Matrix

variable [StiffGeometry]

structure Prepared (S : Setup) : Prop where
  valid : S.P.Valid
  integral : S.Based S.b
  mon (p : S.base.Loop) :
    (S.P.monQ p).val =
      LinearMap.toMatrix S.b S.b (S.walk ℚ _ _ S.based p).toLinearMap
  mark : ∃ v : S.hereB ℤ, S.IsBeacon v ∧ integral.coords v = S.P.η

namespace Prepared

variable {S : Setup} (h : S.Prepared)
include h

lemma mon_eq (p : S.base.Loop) :
    S.P.mon p = S.monodromy S.b h.integral p :=
  (S.eq_monodromy_iff ..).mpr (Units.ext (h.mon p))

lemma coords_mon (p : S.base.Loop) (v) :
    h.integral.coords (S.walk ℤ _ _ S.based p v) =
      (S.P.mon p).val *ᵥ h.integral.coords v := by
  rw [h.mon_eq]
  exact S.coords_monodromy ..

lemma mon_refl : S.P.mon (.refl _) = 1 := by rw [h.mon_eq, Stage.monodromy_refl]

lemma mon_trans (p q : S.base.Loop) :
    S.P.mon (p.trans q) = S.P.mon q * S.P.mon p := by
  rw [h.mon_eq, Stage.monodromy_trans, h.mon_eq q, h.mon_eq p]

lemma repr_mon (p : S.base.Loop) (v) :
    (S.b.repr (S.walk ℚ _ _ S.based p v) : S.indices → ℚ) =
      (S.P.monQ p).val *ᵥ S.b.repr v := by
  rw [h.mon, LinearMap.toMatrix_mulVec_repr]
  rfl

lemma mark_repr {v} (hv : h.integral.coords v = S.P.η) :
    (S.b.repr (S.hereCoeff ℤ ℚ v) : S.indices → ℚ) = S.P.ηQ := by
  funext i
  rw [← h.integral.coords_apply, hv]
  rfl

variable {k : Type} [CommRing k] [Algebra ℚ k]
  {s : k →+* ℂ} {x : k} {z : S.base.plane}

lemma integral_atBasis (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) :
    S.LatticeBasis s x (S.atBasis s x hx γ) :=
  S.walk_basis h.integral hx γ

lemma coords_walk (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) (v) :
    (h.integral_atBasis hx γ).coords (S.walk ℤ s x hx γ v) = h.integral.coords v :=
  S.coords_walk ..

lemma atBasis_toMatrix (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) (p : S.base.Loop) :
    (S.atBasis s x hx γ).toMatrix (S.atBasis s x hx (p.trans γ)) =
      (S.P.monQ p).val := by
  ext i j
  rw [Basis.toMatrix_apply, atBasis_apply, Stage.walk_loop, repr_walk, h.mon,
    LinearMap.toMatrix_apply]
  rfl

end Prepared

end OAI.NumberTheory.Transcendence.MumfordTate.M.Setup
