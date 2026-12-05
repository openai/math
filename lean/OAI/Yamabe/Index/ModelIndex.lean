module

public import OAI.Yamabe.Dirac.SymbolClutching
public import OAI.Yamabe.Index.ModelCriterion
import OAI.Yamabe.Clutching.CanonicalBundle
import OAI.Yamabe.Dirac.CliffordIndex
import OAI.Yamabe.Index.EllipticSymbol
import OAI.Yamabe.Elliptic.AdjointDef
import OAI.Yamabe.Elliptic.SmoothKernel
import OAI.Yamabe.Sobolev.Domain
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Index.SymbolInvariance
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

public noncomputable section
namespace Yamabe

open Manifolds Monopole Index RoundSphere

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
variable {P : Bundle X SO4} {sp : RoundGeometry P}

namespace Index.SymbolModel

/-! ## Additivity -/

variable {m : SymbolModel E F} {n : SymbolModel G H} {z w : ℤ}

private def ClutchedBundle.prod {f : Sp1 → E ≃L[ℝ] E} {g : Sp1 → G ≃L[ℝ] G}
    (p : ClutchedBundle sp f) (q : ClutchedBundle sp g) :
    ClutchedBundle sp (fun u => (f u).prodCongr (g u)) where
  bundle := p.bundle.sum q.bundle
  northFrame x := (p.northFrame x).prodCongr (q.northFrame x)
  southFrame x := (p.southFrame x).prodCongr (q.southFrame x)
  smooth_north := p.smooth_north.prodCongr q.smooth_north
  smooth_south := p.smooth_south.prodCongr q.smooth_south
  clutch x hx v := Prod.ext (p.clutch x hx v.1) (q.clutch x hx v.2)

private def Realization.prod (r : Realization m sp) (s : Realization n sp) :
    Realization (m.prod n) sp where
  p := r.p.prod s.p
  q := r.q.prod s.q
  σ x ξ v := (r.σ x ξ v.1, s.σ x ξ v.2)
  ell := r.ell.prod s.ell
  pos x hx ξ v := Prod.ext (r.pos x hx ξ v.1) (s.pos x hx ξ v.2)
  neg x hx ξ v := Prod.ext (r.neg x hx ξ v.1) (s.neg x hx ξ v.2)

omit [MeasurableSpace X] [BorelSpace X] in
theorem HasIndex.prod (hm : m.HasIndex sp z) (hn : n.HasIndex sp w) :
    (m.prod n).HasIndex sp (z + w) := by
  obtain ⟨r, rfl⟩ := hm
  obtain ⟨s, rfl⟩ := hn
  exact ⟨r.prod s, r.ell.symbolIndex_prod s.ell⟩

/-! ## Invariance under equivalence -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [Model X (Rn 4)] [MeasurableSpace X] [T2Space
    X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]
    [CompactSpace X] [Boundaryless X] in
private theorem va_of_frame {U : VectorBundle X E} {V : VectorBundle X G}
    {s : Set X} (hs : IsOpen s)
    {p : X → E ≃L[ℝ] E} {q : X → G ≃L[ℝ] G}
    {a t : X → E ≃L[ℝ] G}
    (hp : U.SmoothFrameOn ⊤ p s) (hq : V.SmoothFrameOn ⊤ q s) (ha : SmoothOn ⊤ a s)
    (ht : ∀ y ∈ s, ∀ v, t y (p y v) = q y (a y v))
    {x : X} (hx : x ∈ s) :
    (U.hom V).SmoothSectionAt ⊤ (fun y => (t y).toContinuousLinearMap) x := by
  refine Bundle.SmoothSectionOn.smoothSectionAt ?_ (hs.mem_nhds hx)
  refine (hp.arrowCongr hq).smoothSectionOn_iff.mpr (ha.cle_coe.congr fun y hy => ?_)
  apply ContinuousLinearMap.ext
  intro v
  change (q y).symm (t y (p y v)) = a y v
  rw [ht y hy, ContinuousLinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]
    [CompactSpace X] [Boundaryless X] in
private theorem ClutchedBundle.glueIso {f : Sp1 → E ≃L[ℝ] E} {g : Sp1 → G ≃L[ℝ] G}
    (p : ClutchedBundle sp f) (q : ClutchedBundle sp g)
    {a b : X → E ≃L[ℝ] G}
    (ha : SmoothOn ⊤ a sp.positiveChart.region)
    (hb : SmoothOn ⊤ b sp.negativeChart.region)
    (hab : ∀ x ∈ sp.positiveChart.region ∩ sp.negativeChart.region, ∀ v,
      g (sp.eqQuat x) (a x v) = b x (f (sp.eqQuat x) v)) :
    ∃ t : X → E ≃L[ℝ] G,
      (p.bundle.hom q.bundle).SmoothSection ⊤ (fun x => (t x).toContinuousLinearMap) ∧
      (∀ x ∈ sp.positiveChart.region, ∀ v, t x (p.northFrame x v) = q.northFrame x (a x v)) ∧
      (∀ x ∈ sp.negativeChart.region, ∀ v, t x (p.southFrame x v) = q.southFrame x (b x v)) := by
  classical
  let t (x : X) : E ≃L[ℝ] G :=
    if x ∈ sp.positiveChart.region then
      (p.northFrame x).symm.trans ((a x).trans (q.northFrame x))
    else
      (p.southFrame x).symm.trans ((b x).trans (q.southFrame x))
  have hpos : ∀ x ∈ sp.positiveChart.region, ∀ v, t x (p.northFrame x v) = q.northFrame x (a x v) := by
    intro x hx v
    simp only [t, ite_eq_left hx, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  have hneg : ∀ x ∈ sp.negativeChart.region, ∀ v, t x (p.southFrame x v) = q.southFrame x (b x v) := by
    intro x hx v
    by_cases h : x ∈ sp.positiveChart.region
    · obtain ⟨v, rfl⟩ := (f (sp.eqQuat x)).surjective v
      have hx' : x ∈ sp.positiveChart.region ∩ sp.negativeChart.region := ⟨h, hx⟩
      rw [← p.clutch x hx', hpos x h, q.clutch x hx', hab x hx']
    · simp only [t, ite_eq_right h, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨t, fun x => ?_, hpos, hneg⟩
  rcases sp.cover x with h | h
  · exact va_of_frame sp.positiveChart.isOpen p.smooth_north q.smooth_north ha hpos h
  · exact va_of_frame sp.negativeChart.isOpen p.smooth_south q.smooth_south hb hneg h

omit [MeasurableSpace X] [BorelSpace X] in
theorem HasIndex.eq_of_bundleEquivalence
    (hm : m.HasIndex sp z) (hn : n.HasIndex sp w) (h : m.BundleEquivalence n sp) :
    z = w := by
  obtain ⟨r, rfl⟩ := hm
  obtain ⟨s, rfl⟩ := hn
  obtain ⟨a, b, a', b', ha, hb, ha', hb', hs, hs', hra, hrb⟩ := h
  obtain ⟨u, hu, up, un⟩ := r.p.glueIso s.p ha ha' hra
  obtain ⟨v, hv, vp, vn⟩ := r.q.glueIso s.q hb hb' hrb
  refine r.ell.symbolIndex_iso s.ell hu hv (fun x => (u x).bijective) (fun x => (v x).bijective) ?_
  intro x ξ e
  change s.σ x ξ (u x e) = v x (r.σ x ξ e)
  rcases sp.cover x with hx | hx
  · obtain ⟨e, rfl⟩ := (r.p.northFrame x).surjective e
    rw [up x hx, s.pos x hx, r.pos x hx, vp x hx, hs x hx]
  · obtain ⟨e, rfl⟩ := (r.p.southFrame x).surjective e
    rw [un x hx, s.neg x hx, r.neg x hx, vn x hx, hs' x hx]

omit [MeasurableSpace X] [BorelSpace X] in
theorem HasIndex.eq_of_test
    (hm : m.HasIndex sp z) (hn : n.HasIndex sp w) (h : m.Test n) :
    z = w := by
  apply hm.eq_of_bundleEquivalence hn
  obtain ⟨a, b, hs, ha, hb⟩ := h
  exact ⟨fun _ => a, fun _ => b, fun _ => a, fun _ => b,
    smoothOn_const, smoothOn_const, smoothOn_const, smoothOn_const, fun _ _ => hs, fun _ _ => hs,
    fun _ _ => ha _, fun _ _ => hb _⟩

end Index.SymbolModel

/-! ## Realization by associated bundles -/

namespace Dirac.CliffordPair

open Clutching

private def bundle (sp : RoundGeometry P) (k : Fin 3 → ℤ) (ρ : SpinGaugeGroup →G (E ≃L[ℝ] E)) :
    SymbolModel.ClutchedBundle sp (fun u => ρ (combinedClutch k u)) where
  bundle := (sp.canonical k).push ρ
  northFrame x := ρ (sp.canonicalBall k x)
  southFrame x := ρ (sp.canonicalExterior k x)
  smooth_north := (sp.canonicalBall_frame k).push ρ
  smooth_south := (sp.canonicalExterior_frame k).push ρ
  clutch x hx v := by rw [sp.canonical_transition k hx, map_mul]; rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]
    [CompactSpace X] [Boundaryless X] in
private theorem principalSymbol_coeff (r : SymbolData E F) (sp : RoundGeometry P)
    {a : SpinGaugeGroup} {t : Spin4} (h : SpinGaugeGroup.rot a = Spin4.rot t)
    (x : X) (ξ : Rn 4 →L[ℝ] ℝ) (v : E) :
    r.principalSymbol sp.solderForm x ξ (r.ρ a v) = r.τ a (r.σ (SymbolModel.coeff sp t x ξ) v) := by
  rw [← r.adj.equiv]
  have he : SpinGaugeGroup.rotRep a = SO4.gl (Spin4.rot t) := congrArg SO4.gl h
  rw [he, SymbolModel.coeff, ContinuousLinearEquiv.apply_symm_apply]
  rfl

private def rep (r : SymbolData E F) (sp : RoundGeometry P) (k : Fin 3 → ℤ) :
    SymbolModel.Realization (r.symbolModel k) sp where
  p := bundle sp k r.ρ
  q := bundle sp k r.τ
  σ := r.principalSymbol sp.solderForm
  ell := r.ellSym (sp.canonical_good k) (by rw [sp.canonical_rot]; exact sp.smoothSolder)
  pos x _ := r.principalSymbol_coeff sp (sp.canonicalBall_rot k x) x
  neg x _ := r.principalSymbol_coeff sp (sp.canonicalExterior_rot k x) x

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [FiniteDimensional ℝ F] in
theorem has (r : SymbolData E F) (sp : RoundGeometry P) (k : Fin 3 → ℤ) :
    (r.symbolModel k).HasIndex sp (r.index (sp.canonical k) sp.solderForm) :=
  ⟨r.rep sp k, rfl⟩

end Dirac.CliffordPair

end Yamabe

end
end OAI
