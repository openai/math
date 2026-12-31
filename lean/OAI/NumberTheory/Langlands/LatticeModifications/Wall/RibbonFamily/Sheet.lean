module

import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Build
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest

/-!
# Building one joint model in a family

Use a layer augmented with passive parameters. It need not be a
valid layer (dimension, readings, etc.); only the geometric conditions
in `Sheet` are needed. A verdant height invariant under reframing has
a polarised representing model, by the usual universal property. Here
we apply this to a family-wise height.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace RibbonFamily

open Langlands

open Crewed

/-- Mild conditions for the layer encoding an entire family. -/
structure Sheet (O : Layer S) : Prop where
  clean : O.job.Clean
  special : Charted O.sp
  closed : ClosedImm O.spIncl
  range : Set.range (ptMap O.spIncl) = O.genericᶜ

section

variable [LandAPI S]

lemma Sheet.theater (s : Sheet O) (T : Trait S) :
    Theater (X := O.job) (O.reframe T) :=
  ⟨s.clean, lofty _, fun _ _ _ => O.t_lift ..⟩

variable [ChartedAPI R.k]

lemma Sheet.climate (s : Sheet O) {M : Model O T} (c : M.farm.job.Clean) :
    M.farm.Climate := by
  -- As `Model.climate`, with weaker hypothesis.
  have i : ClosedImm M.farm.spIncl := s.closed.base M.sp_cart.flip
  refine ⟨c,LandAPI.fresh M.act,LandAPI.normal M.act c.charted c.normal,
    c.charted.pullback s.special s.clean.charted M.sp_cart,i,?_,?_⟩
  · change Set.range (ptMap M.spIncl) = M.param.sec.zeroSet
    rw [M.sp_cart.range_ptMap, s.range, Set.preimage_compl]
    change M.genericᶜ = _
    rw [M.generic_eq,compl_compl]
  intro W _ u x e
  have t : IsPullback M.farm.gdSp.arr _ _ M.farm.spIncl :=
    M.equivariant_spIncl.cart_of_level rfl
  obtain ⟨a,g,h⟩ := t.exists_lift u x e.symm
  refine ⟨a,h,?_,?_⟩
  · rw [← g]
    ext _ _ : 2
    exact (M.farm.gdSp.tgt _).symm
  · intro Z v b eqn
    have := t.mono_fst_of_mono i.mono
    rw [← cancel_mono M.farm.gdSp.arr, eqn, Category.assoc, g]

end


variable {h : VHeight (O.param T)}

lemma noble_of_model {Y : O.job.Lift} (m : h.IsModel Y.map) :
    Y.Noble := by
  obtain ⟨_,L,-,-,a⟩ := m.polarized
  exact ⟨⟨m.charted,m.normal,by rw [Y.nz]; exact m.dense⟩,m.proper,m.iso,L,a⟩

lemma captured_of_model [ClimateAPI S] {Y : Model O T}
    (m : h.IsModel Y.map) (c : Y.farm.Climate) :
    ∃ d, Y.Captures h d ∧ Y.Yielding d := by
  obtain ⟨n,L,hn,e,a⟩ := m.polarized
  obtain ⟨V,vl,vd⟩ := c.vertical L
  have hn' : (n:ℝ) ≠ 0 := by positivity
  refine ⟨-((n:ℝ)⁻¹ • RealCoeff.of V.div),?_,n,hn,V,?_,vl.symm ▸ a⟩
  · unfold Model.Captures
    let v : VHeight Y.farm.param := h.over Y.map
    have z : VHeight.ofDiv _ V.div = -(n • v) := by
      rw [← VHeight.ofDiv_bare,vd]; exact e
    rw [map_neg,map_smul,VHeight.ofDivR_of,z,smul_neg,neg_neg,
      ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn']
    rfl
  · rw [neg_neg,← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hn']


/-- Invariant on valuation points. -/
def Constant (h : VHeight (O.param T)) : Prop :=
  ∀ (A : ValEnv R.k) (a : (O.reframe T).gd.arr A.R) h₁ h₂,
    h A ⟨(O.reframe T).gd.tgt.app a,h₁⟩ = h A ⟨(O.reframe T).gd.src.app a,h₂⟩

variable [HeightModelAPI R.k]

lemma raises (s : Sheet O) {Y : O.job.Lift} (y : h.IsModel Y.map)
    (c : Constant h) :
    (playbill (O.reframe T)).Raises Y := by
  intro W w m a i e
  let L := playbill (X := O.job) (O.reframe T)
  have src : W.param.Away (O.param T) (m ≫ L.src) := a.comp L.away
  have dst : W.param.Away (O.param T) (m ≫ L.dst) := by
    intro _ x u
    rw [comp_app, ← (O.param T).inv (a := m.app x) ⟨rfl,rfl⟩]
    exact src x u
  refine (y.lift s.clean.charted w.charted w.normal w.dense dst ?_).exists
  have ai : W.param.Away ((O.param T).over Y.map) i := by
    rw [e] at src
    exact src
  have hgt : VHeight.pull dst h = VHeight.pull ai (h.over Y.map) := by
    calc
      _ = VHeight.pull src h := funext fun A => funext fun x => c A (m.app x.1) _ _
      _ = _ := by
        change _ = VHeight.pull (ai.comp ((O.param T).over_away _)) h
        congr 2
  rw [hgt]
  exact y.polarized.represented.pull ai

lemma joint_model [LandAPI S] [LiftAPI R.toGround]
    (s : Sheet O) (v : h.Verdant) (c : Constant h) :
    ∃ M : Model O T, h.IsModel M.map := by
  have p : ∃ Y : O.job.Lift, h.IsModel Y.map := by
    obtain ⟨_,f,y⟩ := v.model s.clean.charted s.clean.normal s.clean.dense
    exact ⟨⟨_,f⟩,y⟩
  obtain ⟨Y,y⟩ := p
  obtain ⟨M,rfl⟩ := (s.theater T).stage (noble_of_model y) (raises s y c)
  exact ⟨M,y⟩

end RibbonFamily
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
