module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Trace.Marble
public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose
public import Mathlib.Data.Pi.Interval
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightBasic

/-!
# Amber API for centers

Two outputs for mosaic centers in a single-slot shape, at an Ordnance:
* A symbol realizing the creator on a plaque, with two complementary
  normal-form formulas, at each depth.
* A criterion for trace of a general supported input against a
  family of price stamps, reducing it to traces on symbols with a
  normal-form formula on one side, issued uniformly in the depth.

These are outputs on the formula/coupon level only, rather than the
full numerical trace statements. See the module docs for symbols,
filled geometrically via the marked WT palette construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space Lab Filter

namespace Brocade

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
    (m : Brocade S) (A : Ordnance S) (d : Dial S σ) (c : m.Seal A.D)

section Costs

variable {m A d c}

lemma Trade.award_live {n} (h : m.Trade A c n) (armed : A.Armed)
    (g : A.Award d) {U} (priced : m.Prices c n U g.X g.fee)
    {y : σ → ℝ} (hy : 0 ≤ y) (ny : y ≠ 0)
    {b : ℝ} (hb : S.Backs m.aperture (d.width y) b) :
    g.Q.Live (g.Q.hor y - b • g.Q.desk.v g.v) := by
  have e := hb.fund (fun _ hw => armed.width g.X hw) h.pos (h.fund priced)
  unfold Counter.Live Counter.Silver
  simp only [map_sub, map_smul, Counter.width_hor, Counter.width_v,
    smul_zero, sub_zero, Counter.fee_hor, Counter.fee_v,
    smul_neg, sub_neg_eq_add, zero_add, Counter.H_hor, Counter.H_v]
  exact ⟨⟨hy,g.fee_eff.effective.smul hb.1,e⟩,ny⟩

end Costs

variable (j : ℕ) (p : Regalia S.Panel)

/-- Symbolic criterion. On an anthem (steady-value, uniformly cheap
family of symbols) carrying the indicated report and coupon, the
stamp of the associated plaque has to inspect as
`B * area * coefficient`. -/
structure Traces (u : S.Panel → σ → ℝ)
    (y : σ → ℝ) (ν : A.D.Trace) (U₀ : Set A.D.Stone)
    (μ : Set A.D.Stone → (A.alcove d).Stamp) (B : ℂ) : Prop where
  coin : A.D.Coin U₀
  trusted {U} : A.D.Coin U → U ⊆ U₀ → (A.alcove d).Trusted (μ U)
  add {U V} : A.D.Coin U → A.D.Coin V → U ∪ V ⊆ U₀ → Disjoint U V →
    ∀ s : A.Anthem d y j,
      s.inspect (μ (U ∪ V)) = s.inspect (μ U) + s.inspect (μ V)
  law {U} (hc : A.D.Coin U) (sub : U ⊆ U₀)
      (s : A.Anthem d y j) (r : ℚ)
      (priced : ∀ n, m.Prices c n U (s.award n).X (s.award n).fee)
      (win : ∀ n, ((s.award n).Q).desk.Formula (s.award n).s [(s.award n).v]
        (r • (s.award n).Q.npoly p u 0)) :
    s.inspect (μ U) = B * ν (LocallyConstant.charFn ℝ hc.clopen) * r

variable [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
  [MarkActionLaws R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [WTProgram R]

variable (i : R.I) (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word)

/-- Realize evaluations on a plaque creator at every depth. -/
def Makes :=
  ∀ u, d.Lifts u →
  ∀ (U : Set A.D.Stone), A.D.Coin U →
  ∀ (hs : A.D.plaques.diagram ⁻¹' U ∈ A.D.plaques.small),
  ∀ n : ℕ+, ∀ᶠ X : A.Rig in atTop, ∃ v w s,
    let g : A.Award d := ⟨X,v,w,s⟩
    g.Valid n ∧ g.Star p u ∧ m.Prices c n U g.X g.fee ∧
      ∀ μ, (A.alcove d).Trusted μ →
        g.inspect μ = ∑ e ∈ Finset.Iic (S.profile i).dim, WTProgram.run A d i j e μ
          (MarkCH.act A.D.wtRep (made e) (MarkCH.std A.D.wtRep (A.D.plaques.chip hs)))

/-- Trace criterion yields trace formula through transpose incidence. -/
def Fret (period : ℚ) :=
  ∀ u, d.Lifts u → ∀ y, (orthant σ).Pos y →
  ∀ (ν : A.D.Trace) (hν : A.D.Balanced ν) U μ (κ : ℂ),
  m.Traces A d c j p u y ν U μ (κ * period) →
  ∀ e, e ≤ (S.profile i).dim → ∀ α, WTProgram.run A d i j e (μ U) α =
    κ * ν.mean hν U
      (MarkCH.echo A.D.wtRep
        (MarkCH.act A.D.wtRep (Corr.transpose (made ((S.profile i).dim - e))) α))

end Brocade
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
