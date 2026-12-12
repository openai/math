module

public import OAI.Yamabe.CountTransfer.Hypotheses
public import OAI.Yamabe.CountTransfer.Integrality
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.CountTransfer.SectorLaw
import OAI.Yamabe.CountTransfer.Gluing
import OAI.Yamabe.CountTransfer.Isolation
import OAI.Yamabe.TorusCap.Marking.NeighborhoodLaw
import OAI.Yamabe.TorusCap.Marking.LocalDegree
import OAI.Yamabe.TorusCap.Marking.RestrictionRules
import OAI.Yamabe.TorusCap.Marking.LabelBasic
import OAI.Yamabe.TorusCap.Slope.SlopeRoots
import OAI.Yamabe.TorusCap.Chambers.CoefficientSum
import OAI.Yamabe.CountTransfer.GlobalPolarization
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

/-!
A global polarization allows signed counts to be summed over all labels. Taking the
absolute value gives the degree of the filling.
-/

namespace OAI

noncomputable section

namespace Yamabe.CountTransfer.SectorSum

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching
open Yamabe.TorusCap.Chambers Yamabe.TorusCap.Marking
open Yamabe.RoundSphere Yamabe.Polarization
open Yamabe.Index.GaugeSign (SymbolAction)

/-- Sum signed counts using a redundant partition. We have pieces indexed
by `I`, with a key in `L` as part of the index. At each key we have one
distinguished piece, which may be empty. We can sum over the distinguished
pieces given coverage, identical pieces and keys at overlaps, and uniqueness
of nonzero contributions at each key.

We only require coverage etc. on the solutions. Reduce to the additivity
rule for pairwise disjoint pieces. -/
private theorem redundant_piece
    {X I L : Type} (sol : X → Prop) (part : I → X → Prop) (c : (X → Prop) → ℤ)
    (key : I → L) (main : L → I) (hk : ∀ l, key (main l) = l)
    (congr : ∀ {V W}, (∀ x, sol x → (V x ↔ W x)) → c V = c W)
    (add : ∀ {J : Type} (f : J → I),
      (∀ x, sol x → ∀ j k, part (f j) x → part (f k) x → j = k) →
      (∀ x, sol x → ∃ j, part (f j) x) →
        c (fun _ => True) = ∑ᶠ j, c (part (f j)))
    (cover : ∀ x, sol x → ∃ i, part i x)
    (overlap : ∀ x, sol x → ∀ i j, part i x → part j x →
      key i = key j ∧ ∀ y, sol y → (part i y ↔ part j y))
    (unique : ∀ i, c (part i) ≠ 0 →
      ∀ x, sol x → (part (main (key i)) x ↔ part i x)) :
    c (fun _ => True) = ∑ᶠ l, c (part (main l)) := by
  -- Index by key and actual subset to remove duplicate pieces.
  let piece (i : I) : L × Set X := (key i, {x | sol x ∧ part i x})
  let J := Set.range piece
  let idx (i : I) : J := ⟨piece i, i, rfl⟩
  have coe {x} (hx : sol x) (i : I) : x ∈ (idx i).1.2 ↔ part i x :=
    ⟨And.right, fun h => ⟨hx, h⟩⟩
  have same {i j} (h : key i = key j ∧ ∀ x, sol x → (part i x ↔ part j x)) :
      idx i = idx j :=
    Subtype.ext (Prod.ext h.1 (Set.ext fun x => and_congr_right (h.2 x)))
  have reps (j : J) : ∃ i, idx i = j := by
    obtain ⟨i, h⟩ := j.2
    exact ⟨i, Subtype.ext h⟩
  choose f hf using reps
  have he (i : I) (x) (hx : sol x) : part (f (idx i)) x ↔ part i x := by
    rw [← coe hx, hf, coe hx]

  have all : c (fun _ => True) = ∑ᶠ j, c (part (f j)) := by
    refine add f ?_ ?_
    · intro x hx j k hj hk'
      rw [← hf j, ← hf k]
      exact same (overlap x hx _ _ hj hk')
    · intro x hx
      obtain ⟨i, hi⟩ := cover x hx
      exact ⟨idx i, (he i x hx).2 hi⟩

  -- Keep just the distinguished ones: image of the key space contains
  -- the support.
  let g (l : L) := idx (main l)
  have left : Function.LeftInverse (fun j : J => j.1.1) g := hk
  have support (j : J) (hne : c (part (f j)) ≠ 0) : j ∈ Set.range g :=
    ⟨key (f j), (same ⟨hk _, unique (f j) hne⟩).trans (hf j)⟩
  rw [all, ← finsum_mem_univ,
    finsum_mem_inter_support_eq' _ Set.univ (Set.range g)
      (fun j h => iff_of_true (Set.mem_univ _) (support j h)),
    finsum_mem_range left.injective]
  exact finsum_congr fun l => congr (he (main l))

variable {s : CountTransfer} {ρ ε : ℝ}

/-! ## Propagation within each sector -/

private theorem count_abs (hs : s.Hypotheses ρ ε) (hsp : s.SectorConditions)
    {t : TorusAngles} (ht : t ∈ (s.slope .new).labels)
    {B v P} (hm : s.Mark .new B v) (hp : IsPolarization B P) :
    s.markedCount .new t B v = some (s.signedMarkedCount .new t B v P).natAbs := by
  have hq : (s.equation .new).RegularBackground B.rotationBundle := by
    rw [hm.rot]; exact hs.filling_equation _
  have cut := isOpenGaugeCondition_gaugeSubgroup (hs.glue .new).smooth_right hm.regular_bundle hm.isMark
  rw [markedCount, signedMarkedCount, Fredholm.signedCount_natAbs hm.regular_bundle hq cut hp (hs.isolated_marked_solutions ht hm),
    Fredholm.count?_some (hsp.integral _ _ hm _), Option.getD_some]

/-- Per-sector rule. Yields z, absolute formulas for any of the marked
bundles in the sector, and one collection realizing the signed formula on a
single bundle. No classification or independent choice of signs needed. -/
private theorem sector (hs : s.Hypotheses ρ ε) (hx : TopologicalSphere (s.filling .new))
    (hsp : s.SectorConditions) (hb : s.SectorLaw) {e} (he : s.Sector e) :
    ∃ z : ℤ,
      (∀ A w, s.Mark .old A w → s.AdmitsMatching .old active₂ e A w →
        s.markedCount .old active₂ A w = some z.natAbs) ∧
      (∀ t ∈ (s.slope .new).labels, ∀ B v,
        s.Mark .new B v → s.AdmitsMatching .new t e B v →
          s.markedCount .new t B v = some ((degreeCoefficient t : ℤ) * z).natAbs) ∧
      ∃ B P, IsPolarization B P ∧
        ∀ t ∈ (s.slope .new).labels, ∃ v, s.Mark .new B v ∧ s.AdmitsMatching .new t e B v ∧
          s.signedMarkedCount .new t B v P = (degreeCoefficient t : ℤ) * z := by
  obtain ⟨d, active, counts, law⟩ := hb _ he
  -- Calibration gives the needed initial vanishings in this sector.
  have inactive (t) (ht : t ∈ (s.slope .old).labels) (hne : t ≠ active₂) :
      (d t).getD 0 = 0 := by
    obtain ⟨A, w, ha, hf⟩ := hs.compatible.fill he ht
    rw [← counts _ _ ht _ _ ha hf]
    exact hs.opening.some.inactive (hs.rotationBundle .old).regular_bundle (hs.glue .old).smooth_right ht hne
      ha.regular_bundle ha.rot ha.charge ha.isMark
  -- MarkedFillings; arrange compatible J data for all new labels simultaneously.
  have ht : activeNew s.index ∈ (s.slope .new).labels := activeNew_mem s.index
  obtain ⟨B, v, hm, hf⟩ := hs.compatible.fill he ht
  obtain ⟨exteriorPolarization, P, hpl, hp, _, family⟩ := hs.compatible.exists_global_polarization hx ht hm hf
  obtain ⟨z, hz, signed⟩ := law exteriorPolarization hpl inactive

  refine ⟨z, ?_, ?_, B, P, hp, ?_⟩
  · intro A w ha hfa
    rw [counts .old _ active₂_mem _ _ ha hfa, hz]
    -- Old active count is defined since it agrees with this new one.
    rw [← active, ← counts _ _ ht _ _ hm hf, count_abs hs hsp ht hm hp, Option.getD_some]
  · intro t ht' B' v' hm' hf'
    obtain ⟨v₁, hm₁, hj⟩ := family t ht'
    rw [counts _ _ ht' _ _ hm' hf', ← counts _ _ ht' _ _ hm₁ hj.matching,
      count_abs hs hsp ht' hm₁ hp, signed t ht' _ _ _ hm₁ hj]
  · intro t ht'
    obtain ⟨v₁, hm₁, hj⟩ := family t ht'
    exact ⟨v₁, hm₁, hj.matching, signed t ht' _ _ _ hm₁ hj⟩

/-- Existence, signing, and uniqueness from the calibrated sector. -/
private theorem calibrated (hs : s.Hypotheses ρ ε) (hx : TopologicalSphere (s.filling .new))
    (hsp : s.SectorConditions) (hb : s.SectorLaw) :
    ∃ z : ℤ, z.natAbs = 2 ∧
      ∃ B P, IsPolarization B P ∧
        ∀ t ∈ (s.slope .new).labels, ∃ v,
          s.Mark .new B v ∧ s.signedMarkedCount .new t B v P = (degreeCoefficient t : ℤ) * z ∧
          ∀ B' v', s.Mark .new B' v' → (s.markedCount .new t B' v').getD 0 ≠ 0 →
            MarkedFillings.EquivalentMarkings (s.glue .new).right B v B' v' := by
  obtain ⟨A, w, hg, hr, hc, hm, two, unique⟩ :=
    hs.opening.some.active (hs.rotationBundle .old).regular_bundle (hs.glue .old).smooth_right
  have ha : s.Mark .old A w := ⟨⟨hg, hr⟩, hc, hm⟩
  have h₂ : active₂ ∈ (s.slope .old).labels := active₂_mem
  obtain ⟨e, he, hfa⟩ := hs.compatible.unfill ha h₂
  obtain ⟨z, old, _, B, P, hp, family⟩ := sector hs hx hsp hb he
  change (s.markedCount .old active₂ A w).getD 2 = 2 at two
  rw [old A w ha hfa] at two
  refine ⟨z, two, B, P, hp, ?_⟩
  intro t ht
  obtain ⟨v, hv, hf, count⟩ := family t ht
  refine ⟨v, hv, count, ?_⟩

  -- Any other nonzero piece must, via its own sector, also produce a
  -- defined nonzero count at the old active label.
  intro B' v' hv' hn
  obtain ⟨e', he', hf'⟩ := hs.compatible.unfill hv' ht
  obtain ⟨z', old', new', _⟩ := sector hs hx hsp hb he'
  obtain ⟨A', w', ha', hfa'⟩ := hs.compatible.fill he' h₂
  have hn₂ : (s.markedCount .old active₂ A' w').getD 0 ≠ 0 := by
    rw [new' t ht B' v' hv' hf'] at hn
    rw [old' A' w' ha' hfa']
    simp only [Option.getD_some, Int.natAbs_mul] at hn ⊢
    exact right_ne_zero_of_mul hn
  -- Equivalence from calibration; transfer it across the fillings.
  have h := unique _ _ ha'.regular_bundle ha'.rot ha'.charge ha'.isMark hn₂
  exact (hs.compatible.same_iff ht hf hf').mpr ((hs.compatible.same_iff h₂ hfa hfa').mp h)

/-! ## Partition on the new filling -/

private structure MarkedSector (s : CountTransfer) (B : Bundle (s.filling .new) SpinGaugeGroup) where
  angles : TorusAngles
  label : angles ∈ (s.slope .new).labels
  marking : DiskBundle → SpinGaugeGroup
  valid_marking : s.Mark .new B marking

namespace MarkedSector

variable {B : Bundle (s.filling .new) SpinGaugeGroup}

local notation "Q" => s.equation FillingSide.new
local notation "j₀" => Glue.right (s.glue FillingSide.new)
local notation "Ω" => Fredholm.SolutionSet Q B
local notation "R" => restriction j₀ B

private def toLabel (i : MarkedSector s B) : (s.slope .new).labels := ⟨i.angles, i.label⟩

private def accepts (i : MarkedSector s B) : Configuration (s.filling .new) → Prop :=
  marked (s.slope .new) i.angles j₀ B i.marking (fun _ => True)

private theorem regular_equation (hs : s.Compatible) (i : MarkedSector s B) :
    (Q).RegularBackground B.rotationBundle := by
  rw [i.valid_marking.rot]; exact hs.filling_equation _

private theorem smooth_restriction (hs : s.Compatible) (i : MarkedSector s B) {c} (hc : Ω c) :
    Bundle.SmoothConfig 1 0 (R i.marking c) := by
  intro x
  exact Bundle.SmoothConfigWithin.of_le
    (xSm_restriction (hs.glue .new).smooth_right i.valid_marking.regular_bundle i.valid_marking.isMark hc.1 x) le_top

/-- Change of marking from `i` to `k`. -/
private def transition (i k : MarkedSector s B) : DiskBundle → SpinGaugeGroup :=
    k.marking * i.marking⁻¹

private theorem transition_is_gauge (i k : MarkedSector s B) :
    Bundle.Gauge 1 1 ⊤ (transition i k) := by
  constructor
  · exact k.valid_marking.isMark.sm.mul i.valid_marking.isMark.sm.inv
  · intro x
    rw [transition, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, k.valid_marking.isMark.rot,
      i.valid_marking.isMark.rot, mul_inv_cancel]

private theorem transition_acts_on_restriction (hs : s.Compatible) (i k : MarkedSector s B) (c) :
    R k.marking c = Bundle.act 1 1 (transition i k) (R i.marking c) := by
  have e : MarkedFillings.capGauge j₀ i.marking k.marking 1 = transition i k := by
    funext; simp [MarkedFillings.capGauge, transition]
  have cov := restriction_act (g := 1) (hs.glue .new).smooth_right i.valid_marking.regular_bundle k.valid_marking.regular_bundle
    i.valid_marking.isMark k.valid_marking.isMark Bundle.Gauge.one c
  rw [Bundle.act_one, e] at cov
  exact cov

/-- For equivalent markings, their transition is null. -/
private theorem transition_nullhomotopic (hsp : s.SectorConditions) (i k : MarkedSector s B)
    (h : MarkedFillings.EquivalentMarkings j₀ B i.marking B k.marking) : HomotopicToOne (transition i k) := by
  obtain ⟨g, hg, hn⟩ := h
  have h₀ := hsp.null _ _ i.valid_marking _ hg
  have eq : transition i k = MarkedFillings.capGauge j₀ i.marking k.marking g * (MarkedFillings.capGauge j₀ i.marking i.marking g)⁻¹ := by
    funext
    simp [transition, MarkedFillings.capGauge, mul_assoc]
  rw [eq]
  exact hn.mul h₀.inv

private theorem cover (hs : s.Hypotheses ρ ε) (i : MarkedSector s B) (c) (hc : Ω c) :
    ∃ k : MarkedSector s B, k.accepts c := by
  have hw := hs.holonomy _ _ _ i.valid_marking c hc.1 hc.2
  obtain ⟨t, ht, g, hg, h⟩ := Label.mark_cover (idx := s.index) (i.smooth_restriction hs.compatible hc) hw
  have hm : s.Mark .new B (g * i.marking) := by
    refine { i.valid_marking with isMark := ⟨hg.smoothBundleMap.mul i.valid_marking.isMark.sm, ?_⟩ }
    intro x
    rw [Pi.mul_apply, map_mul, hg.rotationBundle, one_mul, i.valid_marking.isMark.rot]
  let k : MarkedSector s B := ⟨t, ht, g * i.marking, hm⟩
  have eq : transition i k = g := mul_inv_cancel_right _ _
  refine ⟨k, trivial, ?_⟩
  rw [transition_acts_on_restriction hs.compatible i k c, eq]
  exact h

private theorem accepts_iff (i : MarkedSector s B) (c) :
    i.accepts c ↔ Label.MarkedConfiguration (s.slope .new) i.angles (R i.marking c) :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

private theorem iff_same (hs : s.Compatible) (hsp : s.SectorConditions) (i k : MarkedSector s B)
    (he : i.angles = k.angles) (h : MarkedFillings.EquivalentMarkings j₀ B i.marking B k.marking) (c) (hc : Ω c) :
    i.accepts c ↔ k.accepts c := by
  rw [accepts_iff, accepts_iff, he, transition_acts_on_restriction hs i k c]
  exact (Label.mark_act_null (i.smooth_restriction hs hc)
    ((transition_is_gauge i k).of_le le_top) (transition_nullhomotopic hsp i k h)).symm

/-- Overlap on solutions forces equality of pieces. -/
private theorem overlap (hs : s.Compatible) (c) (hc : Ω c) (i k : MarkedSector s B)
    (hi : i.accepts c) (hk : k.accepts c) :
    i.toLabel = k.toLabel ∧ ∀ c', Ω c' → (i.accepts c' ↔ k.accepts c') := by
  have hg : Bundle.Gauge 1 1 1 (transition i k) := (transition_is_gauge i k).of_le le_top
  rw [accepts_iff] at hi hk
  rw [transition_acts_on_restriction hs i k c] at hk
  have hri := Slope.root_labels i.label
  have hrk := Slope.root_labels k.label
  have he : i.angles = k.angles := labelsNew_unique (k := s.index) i.label k.label
    (Label.isConj_of_mark hri hrk (i.smooth_restriction hs hc) hg hi hk)
  refine ⟨Subtype.ext he, fun c' hc' => ?_⟩
  rw [← he] at hk
  -- Overlap implies permitted winding; this property of the transition
  -- gauge does not depend on the solution.
  have hp := Label.permits_of_mark hri (i.smooth_restriction hs hc) hg hi hk
  rw [accepts_iff, accepts_iff, ← he, transition_acts_on_restriction hs i k c']
  exact (Label.mark_act_iff (i.smooth_restriction hs hc') hg hp).symm

/-! ## Full-cut count on each piece -/

private theorem cut_eq (hsp : s.SectorConditions) (i : MarkedSector s B)
    (g) (hg : B.Gauge B ⊤ g) :
    g ∈ gaugeSubgroup j₀ i.marking ↔ g ∈ Set.univ :=
  ⟨fun _ => Set.mem_univ _, fun _ => hsp.null _ _ i.valid_marking _ (hg.of_le le_top)⟩

private theorem isolatedLocus_accepts (hs : s.Hypotheses ρ ε) (hsp : s.SectorConditions)
    (i : MarkedSector s B) :
    Fredholm.IsolatedLocus Q B Set.univ i.accepts :=
  (hs.isolated_marked_solutions i.label i.valid_marking).congr (i.cut_eq hsp) (fun _ _ => Iff.rfl)

variable {P : s.filling .new → SymbolAction}

private theorem full_count (hs : s.Compatible) (hsp : s.SectorConditions) (hp : IsPolarization B P)
    (i : MarkedSector s B) :
    s.signedMarkedCount .new i.angles B i.marking P = Fredholm.signedCount Q B Set.univ i.accepts P := by
  have cut := isOpenGaugeCondition_gaugeSubgroup (hs.glue .new).smooth_right i.valid_marking.regular_bundle i.valid_marking.isMark
  exact Fredholm.signedCount_congr_cut i.valid_marking.regular_bundle cut (Fredholm.IsOpenGaugeCondition.univ _) hp (i.cut_eq hsp)

/-- If any contributing piece has marking equivalent to the
distinguished one at that label, compute using just the latter. -/
private theorem total_eq (hs : s.Hypotheses ρ ε) (hsp : s.SectorConditions) (hp : IsPolarization B P)
    (main : (s.slope .new).labels → MarkedSector s B) (hk : ∀ t, (main t).toLabel = t)
    (unique : ∀ i : MarkedSector s B, (s.markedCount .new i.angles B i.marking).getD 0 ≠ 0 →
      MarkedFillings.EquivalentMarkings j₀ B (main i.toLabel).marking B i.marking) :
    Fredholm.count? Q B Set.univ (fun _ => True) =
      some (∑ᶠ t, s.signedMarkedCount .new (main t).angles B (main t).marking P).natAbs := by
  let c := fun w => Fredholm.signedCount Q B Set.univ w P
  let i := main ⟨_, activeNew_mem s.index⟩
  have hg := i.valid_marking.regular_bundle
  have hq := i.regular_equation hs.compatible
  have cut := Fredholm.IsOpenGaugeCondition.univ B
  have hI : Fredholm.IsolatedLocus Q B Set.univ (fun _ => True) :=
    hs.endpoint.isolatedLocus B hg i.valid_marking.rot i.valid_marking.charge

  have eq : c (fun _ => True) = ∑ᶠ t, c (main t).accepts := by
    refine redundant_piece Ω accepts c toLabel main hk
      (fun h => Fredholm.signedCount_congr hg hp h) ?_ (i.cover hs) (overlap hs.compatible) ?_
    · intro _ f hd he
      exact Fredholm.signedCount_partition hg hq cut hp hI
        (fun k => (f k).accepts) (fun k => (f k).isolatedLocus_accepts hs hsp)
        hd (fun x hx => ⟨fun _ => he x hx, fun _ => trivial⟩)
    · intro k hn
      have nz : (s.markedCount .new k.angles B k.marking).getD 0 ≠ 0 := by
        rw [count_abs hs hsp k.label k.valid_marking hp, k.full_count hs.compatible hsp hp]
        exact Int.natAbs_ne_zero.mpr hn
      have he := congrArg Subtype.val (hk k.toLabel)
      exact iff_same hs.compatible hsp _ _ he (unique k nz)

  simp_rw [full_count hs.compatible hsp hp]
  unfold c at eq
  rw [← eq, Fredholm.signedCount_natAbs hg hq cut hp hI, Fredholm.count?_some (hsp.integral _ _ i.valid_marking _),
    Option.getD_some]

end MarkedSector

/-! ## Final reassembly -/

private theorem sum_abs (k : ℕ) (z : ℤ) (hz : z.natAbs = 2) :
    (∑ᶠ t : labelsNew k, (degreeCoefficient t : ℤ) * z).natAbs = fillingDegreeFormula k := by
  have : Finite (labelsNew k) := (Slope.new k).finite_labels
  rw [← finsum_mul, ← Nat.cast_finsum, Int.natAbs_mul, Int.natAbs_natCast, hz, mul_comm]
  exact sum_coefficients k

public theorem _root_.OAI.Yamabe.CountTransfer.Hypotheses.hasPredictedDegree (hs : s.Hypotheses ρ ε)
    (hx : TopologicalSphere (s.filling .new))
    (hsp : s.SectorConditions) (hb : s.SectorLaw) : s.HasPredictedDegree := by
  obtain ⟨z, hz, B, P, hp, pieces⟩ := calibrated hs hx hsp hb
  choose v hm signed unique using fun t : (s.slope .new).labels => pieces t t.property
  let main (t : (s.slope .new).labels) : MarkedSector s B := ⟨t, t.property, v t, hm t⟩
  have total := MarkedSector.total_eq hs hsp hp main (fun _ => rfl)
    (fun i => unique i.toLabel B i.marking i.valid_marking)
  have h := hm ⟨_, activeNew_mem s.index⟩
  refine ⟨B, h.regular_bundle, h.rot, h.charge, total.trans ?_⟩
  change some (∑ᶠ t : (s.slope .new).labels, s.signedMarkedCount .new t B (v t) P).natAbs = _
  simp_rw [signed]
  exact congrArg some (sum_abs s.index z hz)

end Yamabe.CountTransfer.SectorSum

end

end OAI
