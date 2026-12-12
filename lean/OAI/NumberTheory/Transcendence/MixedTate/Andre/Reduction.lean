module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.MarkAction
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.OpMT
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XCellBetti

/-!
# Reduction of the André theorem to family stability
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix
open scoped ComplexOrder

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti AGp Groups Exponential Siegel Theta Cell

local notation "qb" => algebraMap qbar ℂ

/-- Compatibility of cell realizations with analytic rotations. -/
def Rotates : Prop :=
  ∀ [ExpTheory]
    {A : AGp (Sp qbar)} (av : A.AbVar),
    letI := av.connected qc
    ∀ {n : Type} [Fintype n] [DecidableEq n] (m : A.Mark qc n)
      (r : (single A.alg).Frames qb 1 n),
      r.b = m.betti →
      r.hsys.dual.PureWeight id (-1) ∧
      ∀ θ, (r.hsys.dual.T (rotParam θ)).val = rot (cx m.J) θ

section

variable [ExpTheory] {A : AGp (Sp qbar)} (av : A.AbVar)
  {n : Type} [Fintype n] [DecidableEq n]

section

variable [PreconnectedSpace (A.pt qc)]

lemma singlePt_betti (m : A.Mark qc n) (i : n) :
    A.singlePt qc ℚ 1 (m.betti i) = m.bettiPt av ℚ i := by
  apply (A.hBettiQ qc).injective
  ext x
  rw [m.betti_eval, m.hBettiQ_bettiPt, Mark.basisRat_repr, Algebra.algebraMap_self_apply]

include av in
lemma exists_mark_betti (b : (single A.alg).BBasis qb 1 n) :
    ∃ m : A.Mark qc n, b = m.betti := by
  obtain ⟨m,h⟩ := Mark.exists_bettiPt av (b.map (A.singlePt qc ℚ 1))
  refine ⟨m, ?_⟩
  ext i
  apply (A.singlePt qc ℚ 1).injective
  rw [singlePt_betti av, h, Module.Basis.map_apply]

lemma ordinaryBasis_mark [HBFinite] (m : A.Mark qc n) :
    ordinaryBasis A.alg qb 1 m.betti = m.bettiAlg av ℂ := by
  ext i
  rw [ordinaryBasis_apply, ← Mark.extendH_bettiAlg]
  exact congrArg _ (singlePt_betti av m i)

end

omit [ExpTheory] in
private lemma skewPart {J P : Matrix n n ℂ} (jsq : J * J = -1)
    (jt : Jᴴ = Jᵀ) (pt : Pᴴ = Pᵀ) (hp : (P * J).PosDef) :
    IsUnit (P - Pᵀ) ∧ (P - Pᵀ) * J = -(Jᵀ * (P - Pᵀ)) := by
  have e := hp.isHermitian.eq
  rw [conjTranspose_mul, jt, pt] at e
  have e' := congrArg (fun X => Jᵀ * X * J) e
  rw [← mul_assoc, ← transpose_mul, jsq, transpose_neg, transpose_one, neg_mul,
    one_mul, neg_mul, mul_assoc, mul_assoc, jsq, mul_neg, mul_one, mul_neg, neg_inj] at e'
  refine ⟨?_, by rw [sub_mul, mul_sub, e', e, neg_sub]⟩
  have q := hp.posSemidef.conjTranspose_mul_mul_same J
  rw [jt, mul_assoc, mul_assoc, jsq, mul_neg, mul_one, mul_neg, ← e'] at q
  have h := (hp.add_posSemidef q).isUnit
  rw [← sub_eq_add_neg, ← sub_mul, isUnit_iff_isUnit_det, det_mul] at h
  rw [isUnit_iff_isUnit_det]
  exact isUnit_of_mul_isUnit_left h

omit [ExpTheory] in
private lemma inter_dual {k : Type} [Fintype k] [DecidableEq k] {U : Matrix k n ℂ}
    {X : GL n ℂ} {Y : GL k ℂ} (h : Uᵀ * Y.val = X.val * Uᵀ) :
    U * (glDual X).val = (glDual Y).val * U := by
  apply transpose_injective
  rw [glDual_val, glDual_val, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose]
  calc
    _ = (X⁻¹).val * (Uᵀ * Y.val * (Y⁻¹).val) := by rw [Matrix.mul_assoc Uᵀ, Units.mul_inv, Matrix.mul_one]
    _ = _ := by rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

def Op.marked (g : Op) (pol : ActionPolar) : OnMarked where
  χ := g.chi
  g := g.homology
  natural ha hb m m' φ U h := by
    apply inter_dual
    have e := g.gl_pull (SP.av ha) (SP.av hb)
      (m.bettiAlg ha ℂ) (m'.bettiAlg hb ℂ) φ.alg
    dsimp only at e
    erw [h.toMatrix_pull ha ℂ hb] at e
    exact e
  similitude {n _ _ A} av m := by
    obtain ⟨ι, _, e, he⟩ := (PSpace.isProjective_iff_rel A.alg).mp av.projective
    let : Nonempty ι := by
      have := (SP.av av).connected
      obtain ⟨i,_⟩ := PSpace.exists_mem_chart
        (PSpace.relSnd _ _ (e.hom (Classical.ofNonempty (α := (SP.av av).alg.X))))
      exact ⟨i⟩
    obtain ⟨P,hP⟩ := pol av m e he
    obtain ⟨Q,q⟩ := hP.rational
    refine ⟨Q - Qᵀ, ?_⟩
    have q' : (Q - Qᵀ).map Rat.cast = P - Pᵀ := by ext; simp [q]
    rw [q']
    have sk := skewPart (by rw [← cx_mul, m.J_sq, cx_neg, cx_one])
      (by ext; simp [cx]) (by ext; simp [q]) hP.pos
    refine ⟨sk.1, sk.2, ?_⟩
    have h := congrArg transpose (hP.similitude g)
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_smul, ← mul_assoc] at h
    rw [mul_sub, sub_mul, hP.similitude, h, smul_sub]

end

theorem OpMT.assemblyStep [ExpTheory] [FamilyTheory] [HomTheory]
    [Algebraize] [Descends] [Family]
    [CMDensity] [CMArithmetic] [RectFamily] [RealizeType] [Chevalley]
    (rotates : Rotates) (polar : ActionPolar) (family : ActionFamily) : OpMT := by
  intro _ g A av n _ _ r
  have := av.connected qc
  obtain ⟨m,hm⟩ := exists_mark_betti av r.b
  rw [hm, ordinaryBasis_mark av]
  let f := g.marked polar
  have mat : Match g f.action := ⟨rfl, fun av m e => f.action_eq _ av m e⟩
  have t : f.action.Transfer := SiegelAction.transfer_of_stable (family g f.action mat)
  obtain ⟨hw,hr⟩ := rotates av m r hm
  refine f.mem_mt_sum t av m _ _ id hw ?_ hr
  intro z
  ext ⟨⟩ ⟨⟩
  change ((z.1 * z.2)⁻¹ : ℂˣ).val = _ * 1
  rw [mul_one]

end OAI.NumberTheory.Transcendence.MixedTate.Andre
