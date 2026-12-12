module

import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMixed
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.MotivicLayer
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ArithmeticTwist

/-! # Framing the twisted cohomology -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta
open Cell Groups Matrix Modular

variable [ArDeck] {A B : CellQ} {i j : ℤ}
  {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (r : A.Frames sQ i a) (s : B.Frames sQ j b) (m n : ℤ)

/-- Twisted arithmetic system. -/
abbrev twistA (r : A.Frames sQ i a) (m : ℤ) := twistQ (r.aSys ⊥) m

lemma ar_twistA : ar (twistA r m) := ar_twistQ (r.isArNori_aSys _) _

section
omit [DecidableEq a]

def vB : H A i ≃ₗ[ℂ] (a → ℂ) := r.bcBasis.equivFun

lemma B_vB (x) : r.B (vB r x) = x := by rw [Frames.B_eq]; exact LinearEquiv.symm_apply_apply ..

lemma vB_B (v) : vB r (r.B v) = v := by rw [Frames.B_eq]; exact LinearEquiv.apply_symm_apply ..

lemma vB_bar (x) : vB r (barH x) = star (vB r x) := by
  apply r.bijective_B.injective
  rw [B_vB, ← r.barB_B, B_vB]
  rfl

lemma RatH.coord {x} (hx : RatH x) : IsRationalPoint ℚ (vB r x) := by
  obtain ⟨y,rfl⟩ := hx
  rw [← r.B_repr, vB_B]
  intro σ h
  exact funext fun _ => map_ratCast σ _
end

lemma vB_act (g : Gauge sQ) (x) :
    vB r (g.actB A i x) = ((r.aSys ⊥).T g).val *ᵥ vB r x := by
  change _ = g.matrix A i r.b *ᵥ _
  rw [← g.matrix_actB]
  exact (LinearMap.toMatrix_mulVec_repr r.bcBasis r.bcBasis (g.actB A i) x).symm

lemma vB_tac (g : Gauge sQ) (x) :
    vB r (tac m g x) = ((twistA r m).T g).val *ᵥ vB r x := by
  have h : (gl1 (ratTate.T g) : ℂ) = g.chi⁻¹ := GSys.tate_gl1 ..
  rw [tac_eq, map_smul, vB_act, twistA, twistQ, RSys.tateTwist_T,
    gl_smul_val, smul_mulVec, Units.val_zpow_eq_zpow_val, h, _root_.zpow_neg,
    _root_.inv_zpow]

lemma F_twistA : (twistA r m).F hg 0 = r.F m := by
  have ht : ratTate.TateAction hg := MumfordTate.gauge_tateAction
  rw [twistA, twistQ, ht.tateTwist_F, zero_add, ← r.arch_F ⊥, ← aSys_arH]
  rfl

variable {m n}

lemma Invariant.coord_fixed {x} (h : Invariant m x) (k) :
    ((twistA r m).gen k).val *ᵥ vB r x = vB r x := by
  cases k with
  | inl g => rw [RSys.gen_inl, ← vB_tac, h.fixed]
  | inr σ => rw [RSys.gen_inr, ← (ar_twistA r m).T_jumpGauge .rat σ.prop, ← vB_tac, h.fixed]

lemma Invariant.mem_filt {x} (h : Invariant m x) :
    x ∈ A.F sQ i m := by
  let r := A.frames sQ i
  have hi : vB r x ∈ (twistA r m).F hg 0 :=
    RSys.hodgePiece_le_F _ _ 0 <| RSys.mem_hodgePiece_zero_iff.mpr fun t => h.coord_fixed r (.inl (hg t))
  rwa [F_twistA, Frames.mem_F, B_vB] at hi

def matB (f : H A i →ₗ[ℂ] H B j) : Matrix b a ℂ :=
  LinearMap.toMatrix r.bcBasis s.bcBasis f

omit [DecidableEq b] in
lemma matB_vB (f) (x) : matB r s f *ᵥ vB r x = vB s (f x) :=
  LinearMap.toMatrix_mulVec_repr r.bcBasis s.bcBasis f x

lemma Before.mat {f} (h : Before m n f) :
    (twistA r m).IsHom (twistA s n) (matB r s f) := by
  apply ((ar_twistA r m).isHom_iff (ar_twistA s n) .rat).mpr
  constructor
  · intro σ hσ
    ext j k
    change σ ((LinearMap.toMatrix r.bcBasis s.bcBasis f) j k) = _
    rw [matB, LinearMap.toMatrix_apply, Frames.bcBasis_apply]
    exact congrFun ((h.rat ⟨_, rfl⟩).coord s σ hσ) j
  · intro g
    refine Matrix.mulVec_injective (funext fun v => ?_)
    obtain ⟨x,rfl⟩ := (vB r).surjective v
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← vB_tac, matB_vB, h.equiv, vB_tac, matB_vB]

end OAI.NumberTheory.Transcendence.MixedTate.Zeta
