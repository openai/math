module

public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Index.TrilinearSymbol
public import OAI.Yamabe.Dirac.CliffordIndexDef
public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Manifolds.Solder.FrameConnection
import OAI.Yamabe.Dirac.CliffordIndex
import OAI.Yamabe.Dirac.SymbolClutching
import OAI.Yamabe.Index.RoundSymbol
import OAI.Yamabe.Gauge.DiracRepresentation
import OAI.Yamabe.Index.SymbolIntertwiners
import OAI.Yamabe.Index.EllipticSymbol
import OAI.Yamabe.Elliptic.AdjointDef
import OAI.Yamabe.Elliptic.SmoothKernel
import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Index.SymbolInvariance
import OAI.Yamabe.Manifolds.Bundle.Tensors

/-!
# Comparison of untwisted spinor indices

The chiral actions for a spin bundle with trivial gauge twist determine the ratio of the trilinear
and matter indices.
-/

namespace OAI

set_option maxSynthPendingDepth 8

namespace Yamabe.Index
open Manifolds Monopole Dirac Clutching
open scoped NormedInstances

venue X E4
variable [CompactSpace X] [Boundaryless X]
variable {E F G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Keep simultaneous track of the model and index of some representation. -/
private def RealizesUntwistedIndex (S : Bundle X Spin4) (θ : Solder X E4) (m : SymbolModel E F)
    (i : ℤ) : Prop :=
  ∃ r : SymbolData E F,
    r.index (S.push SpinGaugeGroup.spin) θ = i ∧
    (∀ v x, r.σ v x = m.symbol v x) ∧
    (∀ s x, r.ρ (SpinGaugeGroup.spin s) x = m.sourceAction s.1 x) ∧
    (∀ s y, r.τ (SpinGaugeGroup.spin s) y = m.targetAction s.2⁻¹ y)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ H]
variable {S : Bundle X Spin4} {θ : Solder X E4}

section

variable (hS : S.Regular ⊤) (hθ : (S.push SpinGaugeGroup.spin).rotationBundle.SmoothSolder ⊤ θ)
include hS hθ
variable {m : SymbolModel E F} {n : SymbolModel G H} {i j : ℤ}

omit [MeasurableSpace X] [BorelSpace X] in
private lemma RealizesUntwistedIndex.prod (h : RealizesUntwistedIndex S θ m i)
    (h' : RealizesUntwistedIndex S θ n j) :
    RealizesUntwistedIndex S θ (m.prod n) (i + j) := by
  obtain ⟨r, rfl, sig, pos, neg⟩ := h
  obtain ⟨r', rfl, sig', pos', neg'⟩ := h'
  exact ⟨r.prod r', r.index_prod r' (hS.push _) hθ,
    fun v x => Prod.ext (sig v x.1) (sig' v x.2),
    fun s x => Prod.ext (pos s x.1) (pos' s x.2),
    fun s x => Prod.ext (neg s x.1) (neg' s x.2)⟩

omit [MeasurableSpace X] [BorelSpace X] in
private lemma RealizesUntwistedIndex.eq (h : RealizesUntwistedIndex S θ m i)
    (h' : RealizesUntwistedIndex S θ n j)
    (test : m.Test n) : i = j := by
  obtain ⟨r, rfl, sig, pos, neg⟩ := h
  obtain ⟨r', rfl, sig', pos', neg'⟩ := h'
  obtain ⟨a, b, c, d, e⟩ := test
  have hB := hS.push SpinGaugeGroup.spin
  refine (r.ellSym hB hθ).symbolIndex_iso (r'.ellSym hB hθ)
    (f := fun _ => a) (g := fun _ => b) ?_ ?_
    (fun _ => a.bijective) (fun _ => b.bijective) ?_
  · refine fun x => Bundle.smoothSectionWithin_intertwiner fun y v => ?_
    change a (r.ρ (SpinGaugeGroup.spin (S.frame x y)) v) = r'.ρ (SpinGaugeGroup.spin (S.frame x y)) (a v)
    rw [pos, pos', d]
  · refine fun x => Bundle.smoothSectionWithin_intertwiner fun y v => ?_
    change b (r.τ (SpinGaugeGroup.spin (S.frame x y)) v) = r'.τ (SpinGaugeGroup.spin (S.frame x y)) (b v)
    rw [neg, neg', e]
  · intro x ξ v
    change r'.σ _ (a v) = b (r.σ _ v)
    rw [sig, sig', c]

end

omit [MeasurableSpace X] [BorelSpace X] in
/-- Ratio of trilinear and all matter indices with trivial gauge twist. -/
public theorem untwisted_trilinear_index (hS : S.Regular ⊤)
    (hθ : (S.push SpinGaugeGroup.spin).rotationBundle.SmoothSolder ⊤ θ) :
    2 * spinorCliffordPair.index (S.push SpinGaugeGroup.spin) θ = 5 * trilinearSymbol.index (S.push SpinGaugeGroup.spin) θ := by
  have cl (u : Sp1) : combinedClutch 0 u = SpinGaugeGroup.spin (u, u⁻¹) := by
    have h : clutchLift 0 u = 1 := by
      simp only [clutchLift, Pi.zero_apply, neg_zero, zpow_zero]
      rfl
    rw [combinedClutch, h, map_one, SpinGaugeGroup.proj_inl]
  have p (s : Spin4) : spinorCliffordPair.ρ (SpinGaugeGroup.spin s) = spinorCliffordPair.ρ (combinedClutch 0 s.1) := by
    simp [cl, SpinGaugeGroup.pos_spin]
  have n (s : Spin4) : spinorCliffordPair.τ (SpinGaugeGroup.spin s) = spinorCliffordPair.τ (combinedClutch 0 s.2⁻¹) := by
    simp [cl, SpinGaugeGroup.neg_spin]
  have m : RealizesUntwistedIndex S θ (spinorCliffordPair.symbolModel 0) (spinorCliffordPair.index (S.push SpinGaugeGroup.spin) θ) :=
    ⟨spinorCliffordPair, rfl, fun _ _ => rfl,
      fun s _ => by rw [CliffordPair.symbolModel_src, p], fun s _ => by rw [CliffordPair.symbolModel_tgt, n]⟩
  have t : RealizesUntwistedIndex S θ (trilinearSymbol.symbolModel 0) (trilinearSymbol.index (S.push SpinGaugeGroup.spin) θ) :=
    ⟨trilinearSymbol, rfl, fun _ _ => rfl,
      fun s x => TrilinearSummand.incl_injective (by rw [CliffordPair.symbolModel_src, trilinearSymbol_ρ, trilinearSymbol_ρ, p]),
      fun s x => TrilinearSummand.incl_injective (by rw [CliffordPair.symbolModel_tgt, trilinearSymbol_τ, trilinearSymbol_τ, n])⟩
  -- 2 M + T ≅ 6 T
  have hz : ![(0 : ℤ), 0, 0] = 0 := by ext i; fin_cases i <;> rfl
  have test := matterExchange 0
  simp only [Pi.zero_apply, hz] at test
  have d := t.prod hS hθ t
  have := RealizesUntwistedIndex.eq hS hθ ((m.prod hS hθ m).prod hS hθ t)
    ((d.prod hS hθ d).prod hS hθ d) test
  omega

end Yamabe.Index

end OAI
