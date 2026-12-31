module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GraphMatch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.SectorError
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.Intrinsic
import OAI.NumberTheory.Langlands.LFieldCountable

/-! # Matching the old arch place and its sectors -/

namespace OAI.NumberTheory.Langlands
open _root_.NumberField

private theorem PlacePt.family {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [StabProjection K] (x : PlacePt K) (v : ∀ F : GField, Place F)
    (compat : ∀ {F E} (h : F ≤ E), (v E).restrict (GField.incl h) = v F)
    (fix : ∀ F (z : TimeGroup K), z • x = x → GalCompact.artin K F z.2 • v F = v F) :
    ∀ F : GField, x.place F.base = v F := by
  let S (F : GField) := placeFiber K F.base (v F)
  have hm : Antitone S := by
    intro F E h y (hy : y.place E.base = _)
    change y.place F.base = _
    rw [←compat h, ← hy]
    exact (y.place_restrict _ (LField.inclClosure_comp_base (GField.toLField_le.mpr h))).symm
  have hc F : IsCompact (S F) := isCompact_placeFiber ..
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hm.directed_ge (fun _ => nonempty_placeFiber ..) hc (fun F => (hc F).isClosed)
  have ep (F : GField) : y.place F.base = v F := Set.mem_iInter.mp hy F
  suffices x.abv = y.abv from fun F => (place_eq_of_abv_eq this _).trans (ep F)
  refine abv_unique (fun r => (y.rational_abv r).symm) ?_
  intro z hz r
  rw [← y.abv_smul z r]
  obtain ⟨F,a,ha⟩ := GField.exists_emb (TimeGroup.gal K z r)
  rw [← ha, ← F.toLField.base_emb F.base.finite, abv_emb, abv_emb,
    place_artin_smul, ep, fix F z hz]

namespace Base
open ArithmeticIntersections Arith

variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

private theorem pick_family {p : Place ℚ} {v : B.R.Place}
    (e : v.Eval) (eq : v = B.rat p) :
    ∃ w : ∀ F : GField, Place F,
      (∀ {F E} (h : F ≤ E), (w E).restrict (GField.incl h) = w F) ∧
      (∀ F, (w F).restrict (algebraMap ℚ F) = p) ∧
      ∀ F u, w F = u ↔ e.Picks (B.place F u) := by
  subst v
  exact ⟨fun F => B.ratSector p e F, fun h => B.restrict_ratSector p e h,
    fun _ => B.restrict_ratSector_rat .., fun _ _ => B.ratSector_eq_iff⟩

end Base

namespace FundamentalCurve.Tower
open ArithmeticIntersections Arith Level

local notation "∞" => Place.ratEquiv.symm none

section
variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  [HaveCompact]

private theorem fixed_phase {F : GField}
    (x : (artin T F).CompactPt) (hx : x.label = none) {z : (artin T F).Z}
    (hz : z • x = x) :
    ((1,z.2) : (artin T F).Z) • x = x := by
  let f (t : ℝ) := ((Multiplicative.ofAdd t,z.2) : (artin T F).Z) • x
  have cf : Continuous f :=
    ((show Continuous (Multiplicative.ofAdd (α := ℝ)) from continuous_id).prodMk
      (continuous_const (y := z.2))).smul (continuous_const (y := x))
  have pre : IsClopen (f ⁻¹' {x}) :=
    (show IsClopen ({x} : Set _) from ⟨isClosed_singleton, x.isOpen_none hx⟩).preimage cf
  have he := pre.eq_univ ⟨z.1.toAdd, hz⟩
  exact Set.eq_univ_iff_forall.mp he 0
end

variable [HaveSpectrum] [HaveStabCompat] [TowerOrbitAPI]
    {B : Base} [B.Valid] [SlopeTensor B.R] [TotalOnKit B.R] [EvalPointKit B.R]
    {T : Tower B} [T.Valid] (ready : ∀ L : T.Level, L.HasPlacements)
    (graph : T.ArchGraph)

include ready graph

private theorem match_none :
    B.compact none = B.rat ∞ := by
  let v : InfinitePlace ScalarArtin.F := Classical.arbitrary _
  change _ = B.place ScalarArtin.F (.infinite v)
  have gh : (artin T ScalarArtin.F).GraphAt (B.rat ∞) := by
    intro z d ε hd he
    obtain ⟨k, h₁, h₂⟩ := graph ScalarArtin.F v z hd he
    refine ⟨_, h₁, ?_⟩
    rw [Subsingleton.elim ((artin T ScalarArtin.F).toArtin le_rfl z.2) 1, inv_one,
      one_smul] at h₂
    exact h₂
  symm
  exact gh.match_arch (ready _) (fun p =>
    Base.Regular.coprime _ (show (.infinite v : Place _) ≠ .finite (botPrime p) from nofun))
    (B.weight_rat_place ∞)

variable [B.R.Grouping] [B.R.GroupingEval]

omit [B.R.Grouping] in
private theorem picks_smul {F : GField} (e : (B.compact none).Eval)
    (v : Place F) (bv : v.restrict (algebraMap ℚ F) = ∞)
    (pv : e.Picks (B.place F v)) (z : (artin T F).Z)
    (hz : z • (artin T F).compactPt none e = (artin T F).compactPt none e) :
    e.Picks (B.place F (((artin T F).toArtin le_rfl z.2)⁻¹ • v)) := by
  let L := artin T F
  let y : L.Z := (1,z.2)
  have one : y.scale = 1 := by simp [y, TimeGroup.scale]
  obtain ⟨v,rfl⟩ : ∃ a : InfinitePlace F, v = a := by
    cases v with
    | finite v => simp at bv
    | infinite v => exact ⟨_,rfl⟩
  have sector (u : Place F) (bu : u.restrict (algebraMap ℚ F) = ∞) :
      (B.place F u).SectorOf (B.compact none) := by
    rw [match_none ready graph]
    exact B.subsector_rat bu
  have xo := CompactPt.isOpen_none (L.compactPt none e) (by simp)
  refine Gauge.picks_match L.upright_placement.rank (ready L y).rank
    (HaveCompact.weight ..) (sector _ bv) (sector _ ?_) ?_ pv
    (xo.preimage (L.continuous_compactPt none)) rfl ?_
  · rw [Place.restrict_smul, bv]
  · intro ε hε
    simpa only [one, mul_one] using graph F v y one_pos hε
  · intro f hf X
    change L.compactPt none f = _ at hf
    let x := L.compactPt none f
    have act : y • x = x := by
      unfold x
      rw [hf]
      exact fixed_phase (L.compactPt none e) (L.label_compactPt ..) hz
    have h := x.trace_translate y X 1
    rw [act, one, one_mul, one_mul] at h
    unfold x at h
    rw [trace_compactPt, trace_compactPt] at h
    exact h.symm

omit ready graph in
public theorem match_of (pres : ∀ L : T.Level, L.HasPlacements)
    (gr : T.ArchGraph) : T.ArchMatch := by
  constructor
  · rintro (_ | p)
    · exact match_none pres gr
    · simp [Base.compact_some, Base.rat_finite]
  · rintro L F h (_ | p) e
    · rw [← restrict_compactPt L.le_full none e, CompactPt.sector_of_full]
      obtain ⟨w, compat, base, picks⟩ := B.pick_family e (match_none pres gr)
      refine (picks ..).mp ((PlacePt.family _ w compat ?_ F).symm)
      intro E z hz
      let M := artin T E
      let y : M.Z := TimeGroup.map M.proj z
      have act : y • M.compactPt none e = M.compactPt none e := by
        change z • (full : T.Level).compactPt none e = _ at hz
        rw [← restrict_compactPt M.le_full none e]
        exact (restrictCompactPt_smul M.le_full z _).symm.trans
          (congrArg (restrictCompactPt M.le_full) hz)
      have eq := picks_smul pres gr e _ (base E) ((picks ..).mp rfl) y act
      rw [← toArtin_proj (L := M) le_rfl]
      exact (eq_inv_smul_iff.mp ((picks ..).mpr eq))
    · erw [sector_compactPt_some]
      exact B.picks_sector p e _

end FundamentalCurve.Tower
end OAI.NumberTheory.Langlands
