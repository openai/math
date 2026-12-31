module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.Roots
import OAI.NumberTheory.Langlands.AG.VerticalCap
import OAI.NumberTheory.Langlands.AG.ECy.ClipPush

/-!
# Vertical valuation identity, masked
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Farm.Fertile

open ECy

variable {R : Roster} {S : Shape R} {O : Layer S}
variable {M : Farm O} {d : ℕ}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
variable [ChartDimAPI R.k] [ECyAPI R.k]
variable [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [EulerOnAPI R.k] [CarrierAPI R.k]
variable [RowsAPI R.k] (h : M.Fertile d) (θ : M.Current d) (μ : O.Tax)

include h

variable {L : VLine M.param} {σ : L.Sec}

set_option backward.isDefEq.respectTransparency.types false in
lemma stencil (he : L.Extends σ) (s : Finset (Fin (M.rowTable d).size))
    (p : Set M.special.space.Pt)
    (hp : ∀ i, i ∈ s ↔ (M.rowTable d).point i ∈ p) :
    ∃ q : Fin (M.rowTable d).size → ℚ,
      (∀ i, ((M.rowTable d).row i).val L.div = q i) ∧
      clip p (cap (eulerAt σ M.spIncl) (O.fdim d) θ) =
        ∑ i ∈ s, q i • M.depositCell d θ i := by
  have hy := h.stage.charted
  have ht := h.row_valid
  choose q hval hq using fun i =>
    he.coeff_vertical h.good.toRegular h.chart h.normal hy h.spdim
      (h.range ▸ h.closed.carries)
      (PQPProper.of_closedImm hy h.chart h.closed).rep
      (ht.top i) (h.root (ht.top i)) (ht.center i).symm θ
  refine ⟨q,hval,ext_coeff hy h.spdim ?_⟩
  intro x hx
  obtain ⟨i,rfl,-⟩ := ht.covers x hx
  rw [coeff_clip hy h.spdim _ _ _ hx,map_sum]
  have inj : Function.Injective (M.rowTable d).point := fun a b e =>
    (ht.covers _ (ht.top b)).unique e rfl
  simp [map_smul,depositCell, coeff_clip hy h.spdim _ _ _ hx, inj.eq_iff, ← hp, hq,deposit]

local notation "C" => M.mint d θ μ

lemma mint_cap (he : L.Extends σ) (ls)
    (hl : ls.length = d) (s : Finset (C).ι) (p : Set M.special.space.Pt)
    (hp : ∀ i x, ptMap M.spIncl x = ((C).row i).center → (i ∈ s ↔ x ∈ p)) :
    ∑ i ∈ s, ((C).row i).eval (RealCoeff.of L.div) * (C).mass ls i =
      μ.cup.app M.special.gd M.special.map ls
        (clip p (cap (eulerAt σ M.spIncl) (O.fdim d) θ)) / d.factorial := by
  obtain ⟨q,hq,e⟩ := h.stencil θ he s p (fun i => hp i _ (h.row_valid.center i))
  erw [e,map_sum,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Parameter.Touch.eval_of, mint_mass _ _ _ _ _ hl, map_smul, Rat.smul_def, mul_assoc,div_eq_mul_inv]
  exact congrArg (· * _) (hq i)

lemma mint_cap_all (he : L.Extends σ) (ls)
    (hl : ls.length = d) :
    ∑ i, ((C).row i).eval (RealCoeff.of L.div) * (C).mass ls i =
      μ.cup.app M.special.gd M.special.map ls
        (cap (eulerAt σ M.spIncl) (O.fdim d) θ) / d.factorial := by
  rw [h.mint_cap θ μ he ls hl _ Set.univ (by simp), clip_univ h.stage.charted h.spdim]

end Farm.Fertile
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
