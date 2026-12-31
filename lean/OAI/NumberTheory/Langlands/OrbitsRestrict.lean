module

public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic

/-!
# Restricting compact points down the tower

A point on a compact orbit has only compact-orbit lifts, so in particular
the compact length evaluations are compatible.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct.QuotientPoints

open ArithmeticIntersections FundamentalCurve

variable {R : Arith} [R.NeutralTensor]
    {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct G} {E : R.wires.SubRightAct H} {q : G →* H}
    (h : D.QuotientPoints E q)

theorem preimage_orbit (x : D.Pt) :
    h.restrict ⁻¹' MulAction.orbit H (h.restrict x) = MulAction.orbit G x := by
  ext y
  constructor
  · rintro ⟨w,he⟩
    obtain ⟨z,rfl⟩ := h.surjective w
    obtain ⟨u,-,hu⟩ := h.fiber_restrict ((h.smul z x).trans he)
    exact ⟨u*z,(mul_smul ..).trans hu⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(h.smul z x).symm⟩

theorem image_orbit (x : D.Pt) :
    h.restrict '' MulAction.orbit G x = MulAction.orbit H (h.restrict x) := by
  rw [← h.preimage_orbit, Set.image_preimage_eq _ h.surjective_restrict]

variable [HavePointCore]

theorem compact_preimage {s : Set E.Pt} (hs : IsCompact s) :
    IsCompact (h.restrict ⁻¹' s) := by
  rw [Pt.embedding.isEmbedding.isCompact_iff]
  have e : Pt.toPoint '' (h.restrict ⁻¹' s) =
      (E.sub.restrictSpec D.sub) ⁻¹' (Pt.toPoint '' s) := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨_,hu,rfl⟩
    · rintro ⟨v,hv,hx⟩
      have hng : ¬ x.IsGeneric := by rw [← h.isGeneric_iff, ← hx]; exact v.ng
      refine ⟨⟨x,hng⟩, ?_, rfl⟩
      change h.restrict _ ∈ s
      rwa [← show v = h.restrict ⟨x,hng⟩ from Pt.injective hx]
  rw [e]
  exact ((hs.image Pt.continuous_toPoint).isClosed.preimage
    (Sub.continuous_restrictSpec ..)).isCompact

theorem isCompact_orbit_restrict_iff (x : D.Pt) :
    IsCompact (MulAction.orbit H (h.restrict x)) ↔ IsCompact (MulAction.orbit G x) := by
  constructor
  · intro hc
    rw [← h.preimage_orbit]
    exact h.compact_preimage hc
  · intro hc
    rw [← h.image_orbit]
    exact hc.image h.continuous_restrict

end OAI.NumberTheory.Langlands.WireSys.SubRightAct.QuotientPoints

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open _root_.MeasureTheory

variable [HaveSpectrum] {B : Base} [B.R.NeutralTensor] [B.Valid]
  {T : Tower B} [T.Valid] {L M N : T.Level} (h : L ≤ M)

theorem isCompact_orbit_restrictPt_iff (x : M.Pt) :
    IsCompact (MulAction.orbit L.Z (restrictPt h x)) ↔ IsCompact (MulAction.orbit M.Z x) :=
  (quotientPoints h).isCompact_orbit_restrict_iff x

/-- Restriction of compact-orbit points. -/
def restrictCompactPt (x : M.CompactPt) : L.CompactPt :=
  ⟨restrictPt h x.pt, (isCompact_orbit_restrictPt_iff h _).mpr x.compact⟩

@[simp] theorem pt_restrictCompactPt (x : M.CompactPt) :
    (restrictCompactPt h x).pt = restrictPt h x.pt := rfl

theorem point_restrictCompactPt (x : M.CompactPt) :
    (restrictCompactPt h x).point = restrictSpec h x.point := rfl

@[fun_prop] theorem continuous_restrictCompactPt : Continuous (restrictCompactPt h) :=
  CompactPt.isEmbedding_pt.continuous_iff.mpr
    ((continuous_restrictPt h).comp CompactPt.continuous_pt)

theorem surjective_restrictCompactPt : Function.Surjective (restrictCompactPt h) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := surjective_restrictPt h x
  exact ⟨⟨y,(isCompact_orbit_restrictPt_iff h y).mp hx⟩,rfl⟩

theorem restrictCompactPt_smul (z : M.Z) (x : M.CompactPt) :
    restrictCompactPt h (z • x) =
      TimeGroup.map (projOfLE h) z • restrictCompactPt h x :=
  CompactPt.pt_injective (restrictPt_smul h z x.pt)

@[simp] theorem restrictCompactPt_refl (L : T.Level) :
    restrictCompactPt (L := L) le_rfl = id :=
  funext fun x => CompactPt.pt_injective (congrFun L.restrictPt_refl x.pt)

theorem restrictCompactPt_trans (k : M ≤ N) (x : N.CompactPt) :
    restrictCompactPt h (restrictCompactPt k x) = restrictCompactPt (h.trans k) x :=
  CompactPt.pt_injective (restrictPt_trans h k x.pt)

theorem restrict_tangent {w : B.R.Place} (e : w.Eval) :
    restrictSpec h (M.tangent e) = L.tangent e :=
  HaveRestricts.realize (quotientPoints h).le e.point

variable [L.CompactLaws] [M.CompactLaws]

theorem restrict_compactPt (v e) :
    restrictCompactPt h (M.compactPt v e) = L.compactPt v e := by
  apply CompactPt.point_injective
  rw [point_restrictCompactPt, point_compactPt, point_compactPt, restrict_tangent]

@[simp] theorem label_restrictCompactPt (x : M.CompactPt) :
    (restrictCompactPt h x).label = x.label := by
  rw [← x.compactPt_eval, restrict_compactPt, label_compactPt, label_compactPt]

theorem map_restrictCompactPt (v) :
    (M.compactLaw v).map (restrictCompactPt h) = L.compactLaw v := by
  rw [compactLaw_eq_map, compactLaw_eq_map, Measure.map_map
    (continuous_restrictCompactPt h).measurable (M.continuous_compactPt v).measurable]
  rw [show restrictCompactPt h ∘ M.compactPt v = _ from funext (restrict_compactPt h v)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
