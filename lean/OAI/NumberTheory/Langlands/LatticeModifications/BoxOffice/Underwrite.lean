module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Creator.Underwritten
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle.Blue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTInjectAPI.InjectAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.CapSalary

/-!
# Underwrite by a bare ceremonial chronicle
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall AG AG.Space _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {R : Roster} {S : Shape R}
    [R.Valid] [PostmarkAPI R.p R.k R.n R.E]
    [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [ProperCancel (Space R.k)] [ChowPointAPI R.k]
    [MarkActionLaws R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E]
    [WTProgram R] [WTBasicAPI R] [WTInjectAPI R]
    {A : Ordnance S} {n : ℕ+}

variable (cheapCredit : ∀ {m : Brocade S} {mark : m.Seal A.D}, m.Trade A mark n →
  A.Body → ∀ {σ : Type} [Finite σ] {d : Dial S σ}, d.Valid →
    ∀ (g : A.Award d) {U}, m.Prices mark n U g.X g.fee → g.Valid n →
      ∀ {p u}, g.Star p u → ∀ {j}, p.Homog j →
        ∀ {y}, 0 ≤ y → y ≠ 0 →
          ∀ {b}, 0 < b → S.Backs m.aperture (d.width y) b →
            (∀ i k, |b * u i k| ≤ y k) → g.Cheap (Subunion.tag p j) b y)
include cheapCredit

lemma underwrite_by_service
    (a : A.WTReady) (arm : A.Armed)
    {c : S.Center} {f : Creator S} (degree : f.j = c.a.dim)
    (m : Brocade S) (mark : m.Seal A.D)
    (hκ : 1 / 4 ≤ m.aperture)
    (trade : m.Trade A mark n)
    (service : ∀ {σ : Type} [Finite σ] (d : Dial S σ), d.Valid →
      ∀ u, d.Lifts u → Serves m mark n c.ermine u (f.price A d)) :
    f.Underwritten A := by
  intro σ _ d M v basis V B T staff pays
  obtain ⟨u,ulift,bound⟩ := basis.fray
  rw [degree]
  refine (service d v u ulift).salary_caps a v staff pays arm ?_
    (Fabric.le_ceiling _ _ _ (Fabric.mem_tags c))
  intro g valid star U priced
  have := v.nonempty
  exact cheapCredit trade a.body v g priced valid star c.ermine_homog
    zero_le_one one_ne_zero (Fabric.radius_pos _ M) (basis.backs v hκ) bound


variable [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]

theorem underwritten [S.NoAux] (f : S.Flare) (k : f.base.Chronicle)
    (blue : k.Blue) (amber : f.BlueAmber k)
    (bare : f.base.ermine.weave f.graph = f.base.ermine)
    (hκ : 1 / 4 ≤ k.market.aperture)
    (clips : A.T.Clips n) (exactOnly : A.N = .exactOnly S)
    (portrait : A.D.Portrait) (era : A.Epoch) :
    (⟨f.m,f.base.i,f.made⟩ : Creator S).Underwritten A := by
  let := f.base.unique
  have degree : f.m = f.base.a.dim :=
    mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0) (f.dim.symm.trans f.base.dim)
  refine underwrite_by_service cheapCredit ⟨inferInstance,era.body,portrait⟩
    era.armed (c := f.base) degree k.market () hκ
    (blue.trade A n clips exactOnly portrait era) ?_
  intro σ _ d valid u lift
  have issues := amber A d n clips exactOnly portrait era valid
  rw [bare] at issues
  intro token
  filter_upwards [issues u lift token.U token.coin token.small] with X hX
  obtain ⟨v,w,s,hvalid,hstar,hprice,hvalue⟩ := hX
  refine ⟨⟨v,w,s⟩, hvalid,hstar,hprice, ?_⟩
  intro μ t
  exact (hvalue μ t).trans (μ.cost_apply ..).symm

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
