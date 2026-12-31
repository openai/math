module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Light
public import OAI.NumberTheory.Langlands.Plaques.WeightFixed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTInjectAPI.InjectAPI
import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.ActStd
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.FundClosed.FrescoClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.BountyTrusted

/-!
# Fixed-weight creator pricing belongs to the split-wage closure
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open AG AG.Space Lab DG Denouement Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {V : Venue (orthant σ)}
    {d : Dial S σ} {p : (A.alcove d).Bounty V} {F : Submodule ℂ (V.C.Obj → ℂ)}

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

variable [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E]
    [WTProgram R]
    {i : R.I} {made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word}
    {j : ℕ}

variable [MarkProper R.p R.k R.n R.E] [ProperCancel (Space R.k)] [ChowPointAPI R.k]
    {T : Tariff}

private theorem bounds (pays : p.Pays T) (v : V.Staffed)
    (st : ∀ e, WTProgram.InjectBound A d i j e)
    (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, V.Funds (ic 1) (C * ‖w‖)
        (fun X => p.price i j made X w) := by
  have hy : (orthant σ).Pos 1 := fun _ => zero_lt_one
  have bd (e) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w X,
      ‖p.income i j e (MarkCH.act _ (made e) (MarkCH.std _ w)) X‖ ≤
      C * ‖w‖ * (V.P.fare (ic 1) X).m := by
    obtain ⟨a,x,inj⟩ := MarkCH.act_std_inject A.D.wtRep (made e)
    obtain ⟨C,hc,f⟩ := (st e).bound x T
    refine ⟨C,hc,fun w X => ?_⟩
    rw [inj,mul_right_comm]
    have g := f (pays.trusted X v) (pays.affords X v hy.nn) zero_lt_one (fun _ => le_rfl) w
    rw [one_pow,div_one] at g
    exact g
  choose C pos h using bd
  refine ⟨∑ e ∈ Finset.Iic (S.profile i).dim, C e, Finset.sum_nonneg fun _ _ => pos _, fun w X => ?_⟩
  dsimp only
  rw [p.price_apply, Finset.sum_mul, Finset.sum_mul]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => h _ w X)

private theorem lift_chip {J D : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [MulAction Jᵐᵒᵖ D] (P : Plaques J D) (K : Subgroup J)
    {s : Set D} (hs : s ∈ P.small) (hf : Plaques.Fixed K s) :
    ∃ U : Set P.Stone, IsClopen U ∧ Plaques.Fixed K U ∧ P.diagram ⁻¹' U = s := by
  obtain ⟨U,u,rfl⟩ := P.exists_lift (P.sub hs)
  refine ⟨U,u,fun j hj => ?_, rfl⟩
  have v := u.preimage (continuous_const_smul (MulOpposite.op j))
  apply (P.extend_preimage_diagram v).symm.trans
  refine Eq.trans (congrArg _ ?_) (P.extend_preimage_diagram u)
  refine Eq.trans ?_ (hf j hj)
  ext
  simp only [Set.mem_preimage,P.diagram_smul]

theorem price_fresco [R.Valid] [WTInjectAPI R]
    (h : A.WTReady) (hd : d.Valid)
    (makes : A.Tango d i j made)
    {w} (hw : w ∈ A.D.plaques.weightsFixed R.JBox) :
    p.Fresco (fun X => p.price i j made X w) := by
  intro v T pays F cl glow
  obtain ⟨C,hc,b⟩ := bounds pays v (WTInjectAPI.injectBound A h d hd i j) made
  let f := LinearMap.pi (p.price i j made)
  let Q := F.comap f
  have hz : ic 1 ∈ (orthant σ).tube := by
    have : (orthant σ).Pos 1 := fun _ => zero_lt_one
    simpa [mem_tube]
  refine A.D.plaques.fixed_test R.JBox R.JBox_co.isCompact (· ∈ Q)
    (cl.preimage v f hz hc b) Q.zero_mem ?_
    (fun _ _ => Q.add_mem) (fun a _ => Q.smul_mem a) hw
  intro s hs fx
  obtain ⟨U,clo,fixed,rfl⟩ := lift_chip _ _ hs fx
  exact glow.price_chip (fun X => pays.trusted X v) makes ⟨clo,fixed⟩ hs

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
