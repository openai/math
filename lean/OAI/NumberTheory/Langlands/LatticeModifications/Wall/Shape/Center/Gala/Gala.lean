module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Harvest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Cape

/-! # Reading harvest values -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

open MvPolynomial

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E]
  {c : S.Center} {B : S.Batan}

structure Gala (c : S.Center) (B : S.Batan) : Prop where
  leg (i) : B.X ⟨c.i,.inl i⟩ = RA.of (A.pull c.trail (chain.H _ _ _ i))
  aux (i) : B.X ⟨c.i,.inr i⟩ = RA.of (A.pull S.arenaAccent
    (A.pull (pi.π _ _) (fruit S ⟨c.i,i⟩)))

namespace Gala
variable (h : c.Gala B)
include h

lemma lining :
    c.lining (c.wagon B ∘ Regalia.kronecker) = RA.of ∘ c.a.tint R.p R.k c.blossom := by
  funext i
  unfold Center.lining
  simp only [Function.comp_apply,c.wagon_kr,signed_inl,h.leg,Mosaic.tint,map_neg,RA.pull_of,
    ← A.pull_comp,← c.blossom_pb.w]
  split <;> simp

lemma basket (e : c.profile.Aux → ℕ) :
    ∏ i, c.wagon B (Regalia.kronecker ⟨c.i,.inr i⟩) ^ e i =
      RA.of (A.pull c.field (Center.basket S (c.rows e))) := by
  let := c.unique
  symm
  rw [Center.basket,Fintype.prod_sigma,Fintype.prod_unique,map_prod,map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [c.wagon_kr,signed_inr,h.aux,RA.pull_of, ← map_pow, ← map_pow,
    ← map_pow, ← map_pow, ← A.pull_comp c.bark]
  rfl


lemma tensor (p e) :
    aeval (c.wagon B ∘ Regalia.kronecker) (c.tensor p e) = RA.of (c.fair p e) := by
  rw [c.tensor_eval,h.lining, fair,map_mul]
  simp only [Function.comp_apply,h.basket]
  rw [Mosaic.dye, ← AlgHom.comp_apply RA.of _ p,comp_aeval]
  rfl

variable [TileOrientation R.p R.k R.n R.E]

lemma readout (hh : c.Harbor) (p e) :
    c.harvest B (c.tensor p e) = (ptDeg R.k
      ((c.orchardOrient.integral (c.fair p e)).eval (ptClass R.k)) : ℝ) := by
  have := hh.orchard.rep.source
  change RA.area _ (aeval (c.wagon B ∘ Regalia.kronecker) _) = _
  rw [h.tensor,RA.area,← RA.measure_integral _ hh.orchard (.id _),
    RA.integral_of,RA.measure,RA.read_of]
  unfold chDeg
  rw [LinearMap.comp_apply]
  rw [show toPt (pt R.k) = 𝟙 _ from rfl,push_id]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Gala
