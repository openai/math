module

public import OAI.Probability.Langlands.Amal.BridgeDescent
import OAI.Probability.Langlands.Amal.Projectors.PinSignal
import OAI.Probability.Langlands.Amal.Projectors.Resonance
import OAI.Probability.Langlands.Amal.Agreement
import OAI.NumberTheory.Langlands.Meter.Joint
import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Obstruction via descent of vector sections
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open Analysis.Langlands NumberTheory.Langlands

open GridSpectrum Meter WireSys _root_.MeasureTheory
open scoped Ac RealOrth

variable {A B : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
  {j : TFun A B} {prob : List (ℕ × ℕ) → ℝ}
  {b : Bridge j prob}
  [LengthComplete B]

section

variable {G V : Type} [Group G] [MeasurableSpace G] [MeasurableSpace V]
  [MulAction G V] [MeasurableSMul₂ G V]
  {W : A}

private theorem transfer [StandardBorelSpace G] [StandardBorelSpace V]
    {u : Stamp (W ⊗ₒ W) G}
    {v : Stamp (b.row ⊗ₒ W) V} {v' : Stamp (b.pin ⊗ₒ j W) V}
    (h : Mirror b v v') (hj : j.toAF.Scales 1)
    (k : Transit u v) :
    Transit (mapPair j hj u) v' := by
  have hu := twins_pair b hj u
  have hv := h.thirteen W
  have hjt := (hu.comm hv k.1.commute).joint
  exact ⟨hjt, (((hu.prod hv k.1 hjt).map _ measurable_smul).matching
    (h.twelve W)).mp k.2⟩

end

private theorem frame (d) : IsBallAction (Orth d) (Ball d) :=
  ⟨d,MulEquiv.refl _,IsometryEquiv.refl _,fun _ _ => rfl⟩

public theorem prove [API] : BridgeDescentAPI where
  obstruction ha j hj hd μ _ k he hdiss hs b := by
    by_contra h₀
    obtain ⟨D⟩ := API.get μ k he hdiss hs (pos_iff_ne_zero.mpr h₀)
    obtain ⟨T⟩ := town b ha
    obtain ⟨u,m,hm,hc,hsec,hvar⟩ := T.resonance D
    obtain ⟨n,h,hagr⟩ := T.pin_beam m hm
    let v := m.map D.v D.measurable_v
    let v' := n.map D.v D.measurable_v
    have hv : Mirror b v v' := h.map D.v D.measurable_v
    have sec' : VecSection (mapPair j hj u) v' := by
      have k' := transfer hv hj hsec
      refine ⟨?_,?_,k'.1,k'.2⟩
      · rw [mass_ofCategory,b.pin_len]
      · unfold Agree cyl13 lcyl at hagr
        unfold Agree v' cyl13 lcyl
        rw [push_map,push_map,hagr]
    have : IsLie (Orth D.n) := ⟨RealOrth.nss⟩
    have := IsLie.isCompactLie (Orth D.n)
    obtain ⟨R,w,sw,hw⟩ := hd hj (Orth D.n) (Ball D.n) (frame _) u v' hc sec'
    have agr := (hv.agree hj w).mpr hw
    exact hvar (agr.left
      (by rw [mass_ofCategory,b.row_len]; exact zero_lt_one)
      (by rw [sw.battery]; exact zero_lt_one) hc.pos)

end OAI.Probability.Langlands.Amal.Projectors
