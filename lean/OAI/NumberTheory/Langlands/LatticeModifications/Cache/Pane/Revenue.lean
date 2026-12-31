module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Market.Wave
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-! Fiscal verification. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stereo Filter Stand


open scoped Ac

structure Deep (H : Heart) : Prop where
  complete : LengthComplete H.C
  uses {M : Type} [GeneralizedBooleanAlgebra M] {X : H.C} {L : M → Sb X} {μ} :
    Revenue L μ → ∀ Ω, Assembly Ω L μ (collect Ω L).β

private theorem cake {C : Ac} [Abel C] [Measured C] {M : Type} [GeneralizedBooleanAlgebra M]
    {X : C} {L : M → Sb X} {μ} (r : Revenue L μ) {w} (h : μ w = 0) : L w = ⊤ := by
  by_contra g
  have z := rk_strictMono (lt_top_iff_ne_top.mpr g)
  rw [Sb.rk_top, Sb.rk_eq] at z
  exact z.not_ge (calc
    _ = _ := ((len C).sb_add_quot (L w)).symm
    _ ≤ _ := add_le_of_nonpos_right ((r.bound w).trans h.le))

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U t.fx t.fy m} {M : Type} [GeneralizedBooleanAlgebra M]
    {σ : Tide.Strait t} {c : Trolley h M} {p : x.Buttons} {s : ℕ → ℕ} {fee : Qty → M → ℝ}

private theorem grows (v : h.seed) :
    Tendsto (fun i => ((x.machine m).bench i).rank (v.grain.aux i))
      U.f (nhds (rank (x.machine m) U v.grain.box)) :=
  ((show h.hedgeX.Grown v.grain from v.2).parcel (0 : Idle)).tends.congr (fun _ => weight_word ..)

theorem Market.fiscal (k : Market p s σ c) (free : Free σ c fee)
    (d : Deep (coeff x U m)) : Fiscal σ c fee := by
  have purse (v u q) (hv : c.HotX v u) (hq : c.HotY q) : Purse σ c fee v u q := by
    have w := k.wide hv hq
    have z := k.wave hv hq
    have r := free.earns w z

    refine ⟨w,z,r,d.uses r _,fun i hi => cake r ?_⟩
    exact mul_eq_zero_of_right _ hi
  refine ⟨d.complete,purse,?_⟩
  intro v w u q e z a b g
  refine (purse _ _ _ a g).funds.attains.trans
    (Eq.trans ?_ (purse _ _ _ b g).funds.attains.symm)
  unfold cost weight Trolley.label
  have j := sub_eq_zero.mp (tendsto_nhds_unique ((grows v).sub (grows w)) z)
  dsimp only
  rw [e,j]

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
