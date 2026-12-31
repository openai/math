module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.PlaceLag
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ArtinFinite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Tilt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Stock
import OAI.NumberTheory.Langlands.Drift

/-! # Invariance and scalar identification -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections Arith WireSys.SubRightAct

open _root_.Filter in
private theorem countable_escape (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] :
    (cocompact X).IsCountablyGenerated := by
  let K := CompactExhaustion.choice X
  suffices (cocompact X).HasBasis (fun _ => True) (fun n => (K n)ᶜ) from
    this.isCountablyGenerated
  refine ⟨fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨t, ht, hts⟩ := hasBasis_cocompact.mem_iff.mp hs
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact ht
    exact ⟨n, trivial, (Set.compl_subset_compl.mpr hn).trans hts⟩
  · rintro ⟨n, -, h⟩
    exact mem_of_superset (K.isCompact n).compl_mem_cocompact h

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} {v : B.R.Place}

def GraphAt (L : T.Level) (v : B.R.Place) : Prop :=
  ∀ z : L.Z, ∀ d ε : ℝ, 0 < d → 0 < ε →
    ∃ g : Gauge L.H,
      g.Approx L.upright v d ε ∧ g.Approx (L.tilted z) v (z.scale*d) ε

variable [SlopeTensor B.R] [EvalPointKit B.R] [HaveSpectrum]
    (ready : L.HasPlacements) (h : L.GraphAt v)
include ready h

private theorem covariant (z : L.Z) (X) :
    ∫ e, L.D.tan e X ∂v.law = ∫ e, L.D.actPoint z (L.D.tan e) X ∂v.law := by
  have m := mean_eq z.scale_pos L.upright_placement.rank (ready z).rank
    (fun Y => by rw [(ready z).deg, L.upright_placement.deg]; simp)
    (h z) X
  simp_rw [L.structured.acts _ _ _, L.D.tan_isTangent v _ _]
  exact m

variable [TotalOnKit B.R] [HaveCompact] [TowerOrbitAPI]
  [Subsingleton L.K]
  (apart : ∀ p, v.Coprime (B.compact (some p)))

include apart

private theorem collapse (x : L.CompactPt) (hx : x.label = none)
    (e : v.Eval) (he : ¬(L.D.tan e).IsGeneric) : L.D.tan e = x.point := by
  have := countable_escape L.Z
  have o := TowerOrbitAPI.level L
  apply L.structured.collapse v.law L.D.tan _ (covariant ready h) x.point _ _ e he
  · intro X
    simp_rw [L.D.tan_isTangent v _ _]
    exact Place.Eval.lowerSemicontinuous_slope v _ _
  · intro z
    exact congrArg CompactPt.point
      (show z • x = x from CompactPt.eq_none (by simp [hx]) hx)
  · intro b ng ne z hz
    let t : L.Pt := ⟨_, ng⟩
    by_cases ht : IsCompact (MulAction.orbit L.Z t)
    · exfalso
      let y : L.CompactPt := ⟨t,ht⟩
      cases hy : y.label with
      | none => exact ne (congrArg CompactPt.point (CompactPt.eq_none hy hx))
      | some p =>
        have : y ∈ Set.range (L.compactPt (some p)) := by rwa [range_compactPt]
        obtain ⟨d, hd⟩ := this
        have heq : L.D.tan d = L.D.tan b :=
          (L.point_compactPt _ d).symm.trans (congrArg CompactPt.point hd)
        exact (o.calibrated _).apart (apart p) _ _ heq
    · exact o.wandering ht z (Pt.injective hz)

theorem GraphAt.match_arch (hv : v.weight = 1) :
    v = B.compact none := by
  apply Gauge.place_eq L.upright_placement.rank hv (HaveCompact.weight ..)
  · intro d ε hd he
    obtain ⟨g, hg, -⟩ := h 1 d ε hd he
    exact ⟨_,hg⟩
  · exact fun _ _ => L.tight none
  · intro k e he f X
    have ng : ¬(L.D.tan e).IsGeneric := fun hgen =>
      he.ne' ((L.D.tan_isTangent _ _ _).symm.trans (hgen.torsion _))
    have eq : L.D.tan e = L.D.tan f :=
      (collapse ready h apart (L.compactPt none f) (by simp) e ng).trans
        (L.point_compactPt _ f)
    exact (L.D.tan_isTangent _ e X).symm.trans ((congrArg (· X) eq).trans
      (L.D.tan_isTangent _ f X))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
