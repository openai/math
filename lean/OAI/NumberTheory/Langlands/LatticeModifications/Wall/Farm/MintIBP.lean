module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.Roots
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.MintCap
import OAI.NumberTheory.Langlands.AG.VLine.VerticalEuler

/-!
# Integration by parts for a minted crop
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Farm

variable {R : Roster} {S : Shape R} {O : Layer S}
variable {M : Farm O} {d : ℕ}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]

variable (θ : M.Current d) (μ : O.Tax)

local notation "C" => M.mint d θ μ

lemma mint_vanish {ls} (hl : ls.length ≠ d) (i) : (C).mass ls i = 0 :=
  ite_eq_right hl

lemma mint_perm {ls lt} (h : ls.Perm lt) (i) : (C).mass ls i = (C).mass lt i := by
  by_cases hl : ls.length = d
  · rw [mint_mass _ _ _ _ _ hl, mint_mass _ _ _ _ _ (h.length_eq.symm.trans hl),
      μ.cup.perm _ h]
  · rw [mint_vanish _ _ hl, mint_vanish _ _ (h.length_eq ▸ hl)]

lemma mint_add (u v ls i) :
    (C).mass ((u+v)::ls) i = (C).mass (u::ls) i + (C).mass (v::ls) i := by
  simp only [mint,List.length_cons]
  split
  · rw [μ.cup.add, add_div]
  · exact (add_zero _).symm

lemma mint_smul (r : ℝ) (u ls i) :
    (C).mass ((r • u)::ls) i = r * (C).mass (u::ls) i := by
  simp only [mint,List.length_cons]
  split
  · rw [μ.cup.smul, smul_eq_mul, mul_div_assoc]
  · exact (mul_zero _).symm


private def Sym (ls : List (EPicR M.special.gd)) (D E : VDivR M.param) : Prop :=
  ∑ i, ((C).row i).eval D * (C).mass (M.cl E :: ls) i =
    ∑ i, ((C).row i).eval E * (C).mass (M.cl D :: ls) i

private lemma expand (R' : M.param.Rows) (ls) (E)
    (base : ∀ d : VDiv M.param, d.Effective → Sym θ μ ls (RealCoeff.of d) E)
    (D) : Sym θ μ ls D E := by
  have add : ∀ D D', Sym θ μ ls D E → Sym θ μ ls D' E → Sym θ μ ls (D + D') E := by
    unfold Sym
    intros
    simp_all only [map_add, mint_add, add_mul, mul_add,Finset.sum_add_distrib]
  have mul : ∀ (r : ℝ) D, Sym θ μ ls D E → Sym θ μ ls (r • D) E := by
    unfold Sym
    intro r D hd
    simp only [map_smul, mint_smul, smul_eq_mul, mul_assoc,
      mul_left_comm _ r, ← Finset.mul_sum, hd]
  induction D using RealCoeff.inductionOn with
  | add => exact add _ _ ‹_› ‹_›
  | smul => exact mul _ _ ‹_›
  | of' d =>
    obtain ⟨n,k⟩ := R'.bounded (RealCoeff.rational_of (-d))
    have d0 := (VDiv.effective_scalar M.param).nsmul n
    have d1 : (d + n • VDiv.scalar M.param).Effective := by
      refine R'.detect _ fun i => ?_
      rw [← Parameter.Touch.eval_of, map_add, map_nsmul, add_comm]
      simpa only [map_neg, sub_neg_eq_add] using! R'.nonneg k.effective i
    simpa using add _ _ (base _ d1) (mul (-1) _ (base _ d0))


variable [ChartDimAPI R.k] [ECyAPI R.k]
variable [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [EulerOnAPI R.k] [CarrierAPI R.k]

variable [RowsAPI R.k] [Cup.API R.k]

lemma Fertile.mint_ibp (h : M.Fertile d) (hv : μ.Valid) (D E ls) :
    ∑ i, ((C).row i).eval D * (C).mass (M.cl E :: ls) i =
      ∑ i, ((C).row i).eval E * (C).mass (M.cl D :: ls) i := by
  by_cases hl : ls.length + 1 = d
  swap
  · simp [mint,hl]
  obtain ⟨r⟩ := M.param.rows h.chart h.normal h.good.dense
  refine expand θ μ r ls E (fun e he => Eq.symm ?_) D
  apply expand θ μ r ls (RealCoeff.of e) _ E
  intro a ha
  obtain ⟨L,rfl,σ,hs⟩ := ha
  obtain ⟨K,rfl,τ,ht⟩ := he
  unfold Sym
  rw [h.mint_cap_all θ μ hs (_ :: ls) hl, h.mint_cap_all θ μ ht (_ :: ls) hl]
  refine congrArg (· / _) ?_
  simp only [cl,LinearMap.comp_apply,VDivR.cls_of]
  exact hv.laws.vertical h.stage h.spdim h.chart h.dim rfl h.airy h.closed
    (h.range.symm ▸ h.good.dense)
    M.gdSp ⟨_,_,hs.inv h.good⟩ ⟨_,_,ht.inv h.good⟩
    ((hs.zero_subset_param h.good.toRegular).trans h.range.ge)
    ((ht.zero_subset_param h.good.toRegular).trans h.range.ge)
    (h.port_mem _) (h.port_mem _) (h.port_list _) θ

end Farm
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
