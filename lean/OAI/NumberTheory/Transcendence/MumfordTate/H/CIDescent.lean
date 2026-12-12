module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIMarking
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgFamilySpec
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Descent by faithfulness

Suppose a projective transformation identifies two complete
intersections, over the complex numbers; deduce equivalence over K
itself, under two hypotheses:

* Middle cohomology detects projective automorphisms.
* In markings based over K, the pullback is rational over K on the
  de Rham side. This holds for example when the Betti matrix gives
  a systems homomorphism.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Module

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI
open Cell Groups

variable {P : Format}

/-- Faithfulness on middle Betti. -/
def Detects (f : Eqns P ℂ) : Prop :=
  ∀ (g : GL P.J ℂ) (h : f.Lift f g),
    pullB (Sp.pt (.id ℂ)) ℂ P.m h.cell = LinearMap.id →
    ∃ a : ℂˣ, g.val = a.val • (1 : Matrix P.J P.J ℂ)

lemma Detects.unique [Geo.Comparison] {X Y : Eqns P ℂ}
    (hx : Detects X)
    {g g' : GL P.J ℂ} (h : X.Lift Y g) (h' : X.Lift Y g')
    (d : pullD P.m h.cell = pullD P.m h'.cell) :
    ∃ a : ℂˣ, g'.val = a.val • g.val := by
  have e : pullD P.m (h'.trans h.symm).cell = LinearMap.id := by
    rw [Eqns.Lift.cell, h'.trans_hom h.symm, singleMap_comp, pullD_comp,
      ← d, ← pullD_comp, Eqns.Lift.cell, ← singleMap_comp,
      h.symm_hom, Iso.hom_inv_id, singleMap_id, pullD_id]
  have betti : pullB (Sp.pt (.id ℂ)) ℂ P.m (h'.trans h.symm).cell = LinearMap.id := by
    ext x
    obtain ⟨y,rfl⟩ := ((IsBC.iff_bijective_id _).mp
      (X.fiberCell.isBC_period (.id ℂ) P.m)).surjective x
    rw [← period_pullD, e]
    rfl
  obtain ⟨a,ha⟩ := hx _ (h'.trans h.symm) betti
  rw [Units.val_mul] at ha
  refine ⟨a, ?_⟩
  rw [← one_mul g'.val, ← g.mul_inv, mul_assoc, ha, Matrix.mul_smul, mul_one]

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

lemma descend_gl [Nonempty n] (g : GL n ℂ)
    (hg : ∀ σ : GalC, Fixes σ K →
      ∃ a : ℂˣ, (GeneralLinearGroup.map σ.toRingHom g).val = a.val • g.val) :
    ∃ (G : GL n K) (u : ℂˣ),
      u.val • g.val = (GeneralLinearGroup.map (algebraMap K ℂ) G).val := by
  obtain ⟨i,j,h⟩ : ∃ i j, g.val i j ≠ 0 := by
    by_contra! e
    exact g.isUnit.ne_zero (Matrix.ext e)
  let u : ℂˣ := (Units.mk0 _ h)⁻¹
  have rat : IsRationalPoint K (u • g) := by
    rw [isRationalPoint_gl_iff, isRationalPoint_matrix_iff, gl_smul_val]
    intro k l σ hσ
    obtain ⟨a,ha⟩ := hg σ hσ
    have e (k l) : σ (g.val k l) = a.val * g.val k l := congrFun (congrFun ha k) l
    change σ ((g.val i j)⁻¹ * g.val k l) = (g.val i j)⁻¹ * g.val k l
    rw [map_mul, map_inv₀, e, e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ a.ne_zero]
  obtain ⟨G,hG⟩ := isRationalPoint_gl_iff_range.mp rat
  exact ⟨G,u,by rw [hG, gl_smul_val]⟩

namespace Eqns

/-- Equation-wise extension of scalars to ℂ. -/
abbrev complexify (f : Eqns P K) := f.map (algebraMap K ℂ)

lemma map_fixed (f : Eqns P K) (σ : GalC) (hs : Fixes σ K) :
    f.complexify.map σ.toRingHom = f.complexify := by
  have e : σ.toRingHom.comp (algebraMap K ℂ) = algebraMap K ℂ := RingHom.ext hs
  rw [complexify, ← map_comp, e]

variable [Geo.Comparison]

omit [DecidableEq n] [Fintype n] in
lemma baseFrame_d_fixed (f : Eqns P K)
    (r : f.frame (algebraMap K ℂ) n) (σ : GalC) (hs : Fixes σ K) (i : n) :
    (f.complexify.cartAlong _ (f.map_fixed σ hs)).pullD P.m ((f.baseFrame r).d i) =
      (f.baseFrame r).d i := by
  have e : σ.toRingHom.comp (algebraMap K ℂ) = algebraMap K ℂ := RingHom.ext hs
  rw [baseFrame_d, ← Along.pullD_comp' _ _ (algebraMap K ℂ) (by rw [← Sp.map_comp, e]),
    cartAlong_comp e _ (f.map_fixed σ hs) rfl]

namespace Lift

variable {f f' : Eqns P K} {g : GL P.J ℂ}
  (h : f.complexify.Lift f'.complexify g)
  (r : f.frame (algebraMap K ℂ) n) (r' : f'.frame (algebraMap K ℂ) n)

abbrev dMatrix := LinearMap.toMatrix (f'.baseFrame r').d (f.baseFrame r).d (pullD P.m h.cell)

/-- Equivariance of the pullback matrix under conjugation. -/
lemma map_dMatrix (σ : GalC) (hs : Fixes σ K)
    (h' : f.complexify.Lift f'.complexify (GeneralLinearGroup.map σ.toRingHom g)) :
    (h.dMatrix r r').map σ.toRingHom = h'.dMatrix r r' := by
  have e : (f.complexify.cartAlong _ (f.map_fixed σ hs)).Comm
      (f'.complexify.cartAlong _ (f'.map_fixed σ hs)) h'.cell h.cell :=
    Along.comm_singleCart (h.map_comm _ _ _ rfl h')
  exact (((Expresses.toMatrix _ _ _).mapₛₗ
      ((f.complexify.cartAlong _ (f.map_fixed σ hs)).pullD P.m)).congr
      (fun _ => by rw [← e.pullD, f'.baseFrame_d_fixed r' σ hs])
      (f.baseFrame_d_fixed r σ hs)).unique
        (Expresses.toMatrix _ _ _) (f.baseFrame r).d.linearIndependent

lemma descend [OrbitSpec] (hf : Detects f.complexify)
    (rat : IsRationalPoint K (h.dMatrix r r')) : f.ProjEquiv f' := by
  have : Nonempty P.J := ⟨0⟩
  obtain ⟨G,u,he⟩ := descend_gl (K := K) g fun σ hs => by
    have h' := h.map_eq _ (f.map_fixed σ hs) (f'.map_fixed σ hs) rfl
    have e : h'.dMatrix r r' = h.dMatrix r r' :=
      (h.map_dMatrix r r' σ hs h').symm.trans (rat _ hs)
    exact hf.unique h h' ((LinearMap.toMatrix _ _).injective e.symm)
  exact ⟨G,OrbitSpec.lift_of_map (algebraMap K ℂ) (h.of_scalar u he)⟩

lemma dR_pull {I : Type*} (sys : FrameRule K I) :
    (sys.obj r').dR (sys.obj r)
      (pullMat (.id ℂ) h.cell (f'.baseFrame r').b (f.baseFrame r).b) =
        h.dMatrix r r' := by
  rw [RSys.dR_eq_iff, FrameRule.obj_P, FrameRule.obj_P, ← f.baseFrame_period r,
    ← f'.baseFrame_period r']
  have hp := Frames.period_pull h.cell (f'.baseFrame r') (f.baseFrame r)
  rw [LinearMap.toMatrixOver, show ⇑(RingHom.id ℂ) = id by rfl, Matrix.map_id] at hp
  exact hp

end Lift
end Eqns

lemma Mark.Rel.descend [Geo.Comparison] [OrbitSpec] {f f' : Eqns P K} {A : ArchInput}
    {b b' : Matrix n n ℚ} {q : ℚ} {z : GL n ℤ}
    {scale : Scale A P (algebraMap K ℂ) q} {hb : q • b = b'}
    {i : Mark A (algebraMap K ℂ) b f} {j : Mark A (algebraMap K ℂ) b f'}
    (rel : Rel (i.baseChange scale hb) (j.baseChange scale hb) z)
    (hf : Detects f.complexify)
    {I : Type*} (sys : FrameRule K I)
    (hom : (sys.obj j.r).IsHom (sys.obj i.r) (zmat z).val) :
    f.ProjEquiv f' := by
  obtain ⟨g,h,hg⟩ := rel
  rw [← hg] at hom
  apply h.descend i.r j.r hf
  rw [← h.dR_pull i.r j.r sys]
  exact hom.rat_dR

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
