module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.Roots
public import OAI.NumberTheory.Langlands.AG.Cup.Detailed
public import OAI.NumberTheory.Langlands.AG.EulerPositive
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.MintIBP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.MintCap
import OAI.NumberTheory.Langlands.AG.Cup.Degree.Valid.ClipLocal

/-!
# Minting a crop from an effective current
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Farm.Fertile

variable {R : Roster} {S : Shape R} {O : Layer S}
variable {M : Farm O} {d : ℕ}

variable (h : M.Fertile d)
include h

private lemma stroke {v : VDivR M.param} (hv : VDivR.Eff v) :
    ∃ D : Cup.Stroke M.special.gd, D.zeros ⊆ ptMap M.spIncl ⁻¹' VDivR.supp v ∧
      ∃ r : ℝ, M.cl v = r • D.cl := by
  obtain ⟨n,hn,a,ha,e⟩ := hv
  obtain ⟨L,rfl,σ,hs⟩ := ha
  let D : Cup.Stroke M.gd := ⟨_,_,hs.inv h.good⟩
  refine ⟨D.pull M.gdSp, ?_, (n : ℝ)⁻¹, ?_⟩
  · rw [D.zeros_pull, VDivR.supp_eq h.good.toRegular hs.effective hn e, hs.supp h.good.toRegular]
    exact subset_rfl
  · have hD : M.cl (RealCoeff.of L.div) = (D.pull M.gdSp).cl := by
      rw [D.cl_pull, cl,LinearMap.comp_apply,VDivR.cls_of]
      rfl
    rw [← hD, ← e, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]

private lemma ticket {ls} (hl : ls.length = d) :
    Cup.Ticket O.spAct.gd (S.overhead O.level) (O.fdim d) M.special.gd M.special.map ls :=
  ⟨h.stage,h.spdim,by rw [hl], h.port_list _⟩


variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
variable [ChartDimAPI R.k] [ECyAPI R.k]
variable [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [EulerOnAPI R.k] [CarrierAPI R.k]

variable [RowsAPI R.k] [Cup.API R.k] [Cup.Detailed R.k] [ECyEulerAPI R.k]
variable {θ : M.Current d} {μ : O.Tax}

lemma alive (he : ECy.Effective θ) (hv : μ.Valid) : (M.mint d θ μ).Minted d θ μ := by
  have hz : ECy.Effective (M.deposit d θ) :=
    he.cap_eulerAt h.chart h.stage.charted h.dim h.spdim h.closed
      (VLine.scalar M.param).line.isLine M.param.sec h.range.ge
  have ht := h.row_valid
  have over (i p) (e : (M.rowTable d).point i ⤳ p) :
      ((M.rowTable d).row i).center ⤳ ptMap M.spIncl p := by
    rw [← ht.center]; exact h.le_iff.mpr e
  have fac : (0 : ℝ) ≤ d.factorial := by positivity
  refine {
    fertile := h
    effective := he
    deposited := hz
    valid := hv
    dim := rfl
    top := fun i => ⟨_,ht.center i,ht.top i⟩
    covers := h.row_covers ht
    cap := h.mint_cap θ μ
    cap_all := h.mint_cap_all θ μ
    vanishes := mint_vanish θ μ
    cup_perm := mint_perm θ μ
    cup_add := mint_add θ μ
    cup_smul := mint_smul θ μ
    ibp := h.mint_ibp θ μ hv
    local_pos := ?_
    locality := ?_
    local_first := ?_
    vertical := ?_ }
  · intro ls i hp
    by_cases hl : ls.length = d
    · rw [mint_mass _ _ _ _ _ hl]
      exact div_nonneg (hv.clip_local (h.ticket hl) (ht.top i)
        (fun L hm p e => hp L hm p (over _ _ e)) hz) fac
    · exact (mint_vanish θ μ hl i).ge
  · intro L i hp hm ls
    by_cases hl : (L::ls).length = d
    · erw [mint_mass _ _ _ _ _ hl, depositCell,
        hv.clip_null (h.ticket hl) (ht.top i)
          (fun p e => hp p (over _ _ e)) (fun p e => hm p (over _ _ e)), zero_div]
    · exact mint_vanish θ μ hl i
  · intro L ls i hf hp
    by_cases hl : (L::ls).length = d
    · rw [mint_mass _ _ _ _ _ hl]
      exact div_nonneg (hv.clip_first (h.ticket hl) (ht.top i) (hf _ (ht.center i))
        (fun L hm p e => hp L hm p (over _ _ e)) hz) fac
    · exact (mint_vanish θ μ hl i).ge
  · intro ds hd i hd' ls
    by_cases hl : (ds.map M.cl ++ ls).length = d
    · erw [mint_mass _ _ _ _ _ hl, depositCell,
        hv.clip_vanish (h.ticket hl) (ht.top i)
          (fun _ mem => h.stroke (hd _ mem)) (fun p e => hd' _ (over _ _ e)), zero_div]
    · exact mint_vanish θ μ hl i

omit h in
theorem tithe : TitheAPI R where
  rowTable_valid h := h.row_valid
  minted h := h.alive

end Farm.Fertile
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
