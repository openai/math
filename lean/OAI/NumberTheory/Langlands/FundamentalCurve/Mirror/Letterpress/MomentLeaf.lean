module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Letterpress.MomentPair
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Returns

/-! Toll moments on the leaf from cloud weights. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle ED Code Torsion Filter Topology
open Matrix
open scoped Ac Space
set_option autoImplicit false
open Var
open scoped Classical

namespace Letterpress

variable {M : ModeAlg} {N C D : Ac.{0}}
variable [Tensor N] [Tensor C] [Abel C] [Tensor D] [Abel D]
variable [Measured C] [TensorMeasured C] [Measured D]
variable {S : Stage M N C} {Λ I : Type} {U : UFrame I}
variable {X : I → C} {r : Negative S X Λ} {z : D} (p : Print U r z)

open Marker

variable [Fintype Λ] {τ : BaseToll Λ}
variable [LengthComplete C]

omit [Fintype Λ] in
private lemma share {free bid} (hc : IsCloud U r τ) (h : p.Ready τ free bid) (i k) :
    (r.tray i).prob k = rk ((p.G i).split.block k) := by
  rw [Sleeve.prob,hc.1,div_one,FlagChain.mass,
    ←(p.G i).range, ←h.dom, ←h.ker]
  have e := ((p.G i).cut k).len_push (len C) ⊤
  simp [(p.G i).mulVal] at e
  simp only [Sb.rk_eq]
  linarith

private lemma vanishes {free bid} (hc : IsCloud U r τ) (h : p.Ready τ free bid)
    {g : Λ → ℝ}
    (lim : Tendsto (fun i => (r.tray i).expect (fun k => g (r.tag i k))) U.f (𝓝 0)) :
    ∑ l, g (l ()) * rk (cell p .leaf l) = 0 := by
  apply tendsto_nhds_unique ((press p .leaf).weights (key r .leaf) (fun l => g (l ())))
  refine lim.congr (fun i => ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, share p hc h]
  rfl

def compress (L : Rows₂ (Lane .leaf)) : W₂ := Matrix.of fun i => L ((),i)


omit [Fintype Λ] in
lemma leaf_compress (L : Rows₂ (Lane .leaf)) (l : (Spindle.Tree.leaf).pos → Λ) :
    Lᵀ * wordToll τ .leaf l * L = (compress L)ᵀ * τ (l ()) * compress L := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Tree.pos,Tree.shape,Shape.pos,wordToll,compress]

/-- Coefficient contributed by rank-one width wwᵀ. -/
private def coeff (B : W₂) (x y : ℤ) : ℝ :=
  x*x*B 1 1 + y*y*B 0 0 - x*y*((B 0 1 : ℝ) + B 1 0)

private lemma expand (B L T : W₂) (ht : T.IsSymm) :
    ((B + Lᵀ * T * L).det : ℝ) = B.det +
      coeff B (L 0 0) (L 0 1) * dots T 0 +
      coeff B (L 1 0) (L 1 1) * dots T 1 +
      coeff B (L 0 0+L 1 0) (L 0 1+L 1 1) * dots T 2 +
      (L.det : ℝ)^2 * Spindle.det (dots T) := by
  simp [det_fin_two,Matrix.mul_apply,Fin.sum_univ_two,coeff,dots,
    Spindle.det,ht.apply 0 1]
  ring


lemma weigh [TensorMeasured D] {free bid} (hc : IsCloud U r τ) (h : p.Ready τ free bid) :
    Weighed p τ := by
  obtain ⟨_,_,k⟩ := hc.2
  have m j := vanishes p hc h (g:=fun a => dots (τ a) j) (k.mean j)
  have d := vanishes p hc h (g:=fun a => Spindle.det (dots (τ a))) k.dt
  intro w
  refine Sharp.balanced ?_ k.symm
  induction w with
  | pair _ _ a b => exact a.pair b
  | leaf =>
    intro L B
    simp only [shifted,leaf_compress, fun a => expand B (compress L) (τ a) (k.symm a),
      add_mul,Finset.sum_add_distrib]
    simp_rw [mul_assoc,←Finset.mul_sum,m,d]
    ring

end Letterpress

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
