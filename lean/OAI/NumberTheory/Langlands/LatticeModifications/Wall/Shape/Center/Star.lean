module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Hem
public import OAI.NumberTheory.Langlands.AG.ChowDegree
public import OAI.NumberTheory.Langlands.AG.Chern
import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Moss
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Blend

/-!
# A trace polynomial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R} (c : S.Center)
open Rialto AG AG.Space _root_.CategoryTheory MvPolynomial

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] (z : c.Quill)

/-- Horizontal integral one. -/
structure Star (seer : Regalia S.Panel) : Prop where
  homog : seer.Homog z.m
  norm : c.trimYard z (seer.normal X 0) = 1

lemma exists_star [MassAPI R.k] [ChernAPI R.k] : ∃ seer, c.Star z seer := by
  have pull i : A.pull (c.trim z).ι (c.panels (c.idx i)) =
      c1 ((c.profile.castLine c.a R.k i).pull (c.trim z).ι) := by
    rw [c1_pull,panels,c.idx.symm_apply_apply]
  obtain ⟨x,hx,one⟩ := (c.trim z).panorama.top_one
  obtain ⟨p,hp,e⟩ := (c.trim z).panorama.generate hx
  refine ⟨Regalia.fringe (rename c.idx p), ⟨hp.rename_isHomogeneous.rename_isHomogeneous,?_⟩⟩
  rw [Regalia.fringe_normal,aeval_X_left,AlgHom.id_apply]
  let ι := (c.trim z).ι
  let v := A.pull ι
  change (flatOp _).integral (v (aeval c.panels (rename c.idx p))) = _
  rw [aeval_rename,comp_aeval_apply, show (fun i => v ((c.panels ∘ c.idx) i)) = _ from funext pull,e,one]

section

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Good (pt k)]

def spot : A (pt k) →ₗ[ℚ] ℚ :=
  (ptDeg k).comp (Op.onClass (ptClass k) (𝟙 _))

variable [CycleAPI k]

lemma spot_one : spot (1 : A (pt k)) = 1 := by
  change ptDeg k ((Op.unit _).eval (ptClass k)) = _
  rw [Op.unit_eval,ptDeg_ptClass]

lemma spot_injective [ChowPointAPI k] : Function.Injective (spot (k := k)) := by
  intro x y h
  apply (pt_duality k).ext
  calc
    _ = spot x • (ptClass k) := (ptDeg_spec _).symm
    _ = _ := by rw [h]; exact ptDeg_spec _

end

variable [Good (pt R.k)]

def card : MvPolynomial S.Panel ℚ →ₗ[ℚ] ℚ :=
  spot.comp (c.trimYard z)

variable [CycleAPI R.k] {c} {z : c.Quill}

lemma Star.one {seer} (h : c.Star z seer) :
    c.card z (seer.normal X 0) = 1 := by
  rw [card,LinearMap.comp_apply,h.norm,spot_one]

variable [ChernAPI R.k]

lemma terminal [MassAPI R.k] [ChowPointAPI R.k]
    {p} (hp : IsHomogeneous p z.m) (zero : c.card z p = 0) :
    A.pull (c.trim z).ι (aeval c.panels p) = 0 := by
  have deg := Mosaic.aeval_degree R.k c.panels (fun _ => c1_degree _) hp
  apply (c.trim z).panorama.top_test (deg.pull _)
  apply spot_injective
  rw [map_zero]
  exact zero

lemma Star.terminal [MassAPI R.k] [ChowPointAPI R.k] {seer} (h : c.Star z seer)
    {p} (hp : IsHomogeneous p z.m) :
    A.pull (c.trim z).ι (aeval c.panels (p - c.card z p • seer.normal X 0)) = 0 := by
  apply Center.terminal
  · refine hp.sub (?_)
    have hs := h.homog.homogeneous_normal (X (R := ℚ)) (isHomogeneous_X ℚ) 0
      (isHomogeneous_zero ..)
    exact (homogeneousSubmodule _ _ _).smul_mem _ hs
  · rw [map_sub,map_smul,h.one,smul_eq_mul,mul_one,sub_self]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R} (c : S.Center)
open Rialto AG AG.Space _root_.CategoryTheory MvPolynomial

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

abbrev carpet := c.a.velvet R.k
def leg : c.profile.Leg → A c.carpet := fun i => c1 (c.a.ruff R.k i)

def cut (p : MvPolynomial c.profile.Leg ℚ) :=
  (flatOp (toPt c.carpet)).integral (aeval c.leg p)

section

variable [ChernAPI R.k]

lemma pull_leg :
    (A.pull (c.profile.castVelvet c.a R.k)) ∘ c.leg = c.lining c.panels := by
  -- dual identity as in Comet
  have dual (L : QC.Line c.carpet) : c1 L.dual = -c1 L := by
    rw [eq_neg_iff_add_eq_zero, ← c1_mul]
    apply (c1_iso (M := QC.Line.one _) L.evalIso).trans
    have e : c1 ((QC.Line.one _).mul L) = c1 L := c1_iso (QC.tensorLid _)
    rwa [c1_mul,add_eq_right] at e
  funext i
  rw [Function.comp_apply,leg,lining,panels,← idx_apply,c.idx.symm_apply_apply,
    Profile.castLine,c1_pull]
  split
  · rw [dual,map_neg,neg_neg]
  · rfl

variable [MassAPI R.k]

lemma yard_tensor
    (p : MvPolynomial c.profile.Leg ℚ) (e : c.profile.Aux → ℕ) :
    c.yard (c.tensor p e) = if e = c.profile.dim then c.cut p else 0 := by
  have he (i) : c.panels ⟨c.i,.inr i⟩ = c1 (c.profile.castLine c.a R.k (.inr i)) := by
    rw [panels,← idx_apply,c.idx.symm_apply_apply]
  change (flatOp _).integral (aeval c.panels _) = _
  rw [tensor_eval, ← pull_leg]
  simp only [Function.comp_def]
  rw [← comp_aeval_apply c.leg]
  simp only [he]
  exact MassAPI.cast_integral c.profile c.a (aeval c.leg p) e

variable [Good (pt R.k)]

lemma yard_price
    {v : MvPolynomial S.Panel ℚ →ₗ[ℚ] ℝ}
    (hv : ∀ p e, v (c.tensor p e) = if e = c.profile.dim then (spot (c.cut p) : ℝ) else 0)
    (p) : v p = spot (c.yard p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,hp,hq,map_add,map_add,Rat.cast_add]
  | monomial d r =>
    obtain ⟨p,e,k,he,_,_⟩ := c.tensor_monomial d r
    rw [← he,hv,c.yard_tensor]
    split
    · rfl
    · rw [map_zero,Rat.cast_zero]

end

variable [MassAPI R.k] [Good (pt R.k)]
variable [CourtAPI] [FlatAPI R.k] [ProperCancel (Space R.k)] {c}

lemma Spec.price {z : c.Quill} {q : c.Ink} (h : c.Spec z q)
    {v : MvPolynomial S.Panel ℚ →ₗ[ℚ] ℝ}
    (hv : ∀ p, v p = spot (c.yard p)) (p) :
    v (c.blended q * p) = c.card z p := by
  rw [hv,h.integral]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
