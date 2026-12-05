module

public import OAI.Yamabe.CountTransfer.Hypotheses
public import OAI.Yamabe.CountTransfer.Integrality
import OAI.Yamabe.CountTransfer.Gluing
import OAI.Yamabe.CountTransfer.Isolation
import OAI.Yamabe.TorusCap.Marking.NeighborhoodLaw
import OAI.Yamabe.TorusCap.Marking.LocalDegree
import OAI.Yamabe.TorusCap.Marking.RestrictionRules
import OAI.Yamabe.TorusCap.Marking.LabelBasic
import OAI.Yamabe.TorusCap.Slope.SlopeRoots
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Fredholm.MonopoleCount

namespace OAI

set_option autoImplicit false

noncomputable section

namespace Yamabe.CountTransfer.SectorSum

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching
open Yamabe.TorusCap.Chambers Yamabe.TorusCap.Marking

/-- Use an absolutely valued count on a possibly redundant partition.
Here inhabited overlaps suffice to identify the pieces (on the solution
locus). Reduce to the additivity rule for pairwise disjoint pieces.
All the data are type-indexed; we don't need any quotient of sectors. -/
private theorem redundant_piece
    {X I : Type} (sol : X → Prop) (part : I → X → Prop) (c : (X → Prop) → ℕ)
    (i : I)
    (congr : ∀ {V W}, (∀ x, sol x → (V x ↔ W x)) → c V = c W)
    (add : ∀ {J : Type} (f : J → I),
      (∀ x, sol x → ∀ j k, part (f j) x → part (f k) x → j = k) →
      (∀ x, sol x → ∃ j, part (f j) x) →
      ∀ j, (∀ k, k ≠ j → c (part (f k)) = 0) →
        c (fun _ => True) = c (part (f j)))
    (cover : ∀ x, sol x → ∃ j, part j x)
    (overlap : ∀ x, sol x → ∀ j k, part j x → part k x →
      ∀ y, sol y → (part j y ↔ part k y))
    (unique : ∀ j, c (part j) ≠ 0 →
      ∀ x, sol x → (part i x ↔ part j x)) :
    c (fun _ => True) = c (part i) := by
  let piece (j : I) : Set X := {x | sol x ∧ part j x}
  let J := Set.range piece
  let idx (j : I) : J := ⟨piece j, j, rfl⟩
  have coe {x} (hx : sol x) (j : I) : x ∈ (idx j).1 ↔ part j x :=
    ⟨And.right, fun h => ⟨hx, h⟩⟩
  have same {j k} (h : ∀ x, sol x → (part j x ↔ part k x)) :
      idx j = idx k :=
    Subtype.ext (Set.ext fun x => and_congr_right (h x))
  have reps (j : J) : ∃ k, idx k = j := by
    obtain ⟨k, h⟩ := j.2
    exact ⟨k, Subtype.ext h⟩
  choose f hf using reps
  have he (j : I) (x) (hx : sol x) : part (f (idx j)) x ↔ part j x := by
    rw [← coe hx, hf, coe hx]
  refine (add f ?_ ?_ (idx i) ?_).trans (congr (he i))
  · intro x hx j k hj hk
    rw [← hf j, ← hf k]
    exact same (overlap x hx _ _ hj hk)
  · intro x hx
    obtain ⟨j, hj⟩ := cover x hx
    exact ⟨idx j, (he j x hx).2 hj⟩
  · intro k hk
    by_contra hn
    exact hk ((same (unique (f k) hn)).trans (hf k)).symm

variable {s : CountTransfer} {ρ ε : ℝ}

/-! ## Transporting the active class -/

/-- All counts at labels other than the active one vanish (if defined). -/
private def VanishingCount (s : CountTransfer) (p : Slope) (a : TorusAngles) : Prop :=
  ∀ B v, s.Mark p B v →
    ∀ t ∈ p.labels, t ≠ a → (s.markedCount p t B v).getD 0 = 0

/-- At the active label one can choose a marking with count 2 if defined,
such that all markings with nonzero count there are equivalent to it. -/
private def ActiveCountTwo (s : CountTransfer) (p : Slope) (a : TorusAngles) : Prop :=
  ∃ B v, s.Mark p B v ∧
    (s.markedCount p a B v).getD 2 = 2 ∧
    ∀ B' v', s.Mark p B' v' → (s.markedCount p a B' v').getD 0 ≠ 0 →
      MarkedFillings.EquivalentMarkings (s.glue p).right B v B' v'

private theorem vanishing_of_transfer (hs : s.Compatible) (hb : s.SectorLaw)
    (h : VanishingCount s .old active₂) :
    VanishingCount s .new active₃ := by
  intro B v hm t ht ht'
  obtain ⟨e, he, hf⟩ := hs.unfill hm ht
  obtain ⟨d, tool, counts⟩ := hb _ he
  rw [counts _ _ ht _ _ hm hf]
  refine tool.inactive ?_ t ht ht'
  intro u hu hu'
  change u ∈ Slope.old.labels at hu
  obtain ⟨A, w, ha, hf₂⟩ := hs.fill he hu
  rw [← counts _ _ hu _ _ ha hf₂]
  exact h _ _ ha u hu hu'

private theorem active_eq (hb : s.SectorLaw)
    {e : FramedBundle s.exterior Tor3 SpinGaugeGroup} (he : s.Sector e)
    {A w} (ha : s.Mark .old A w) (hf : s.AdmitsMatching .old active₂ e A w)
    {B v} (hm : s.Mark .new B v) (hf' : s.AdmitsMatching .new active₃ e B v) :
    s.markedCount .old active₂ A w = s.markedCount .new active₃ B v := by
  obtain ⟨d, tool, counts⟩ := hb _ he
  rw [counts .old _ active₂_mem _ _ ha hf,
    counts .new _ active₃_mem _ _ hm hf']
  exact tool.active

private theorem active_count_two_of_transfer (hs : s.Compatible) (hb : s.SectorLaw)
    (h : ActiveCountTwo s .old active₂) :
    ActiveCountTwo s .new active₃ := by
  have h₂ : active₂ ∈ Slope.old.labels := active₂_mem
  have h₃ : active₃ ∈ Slope.new.labels := active₃_mem
  obtain ⟨A, w, ha, two, unique⟩ := h
  obtain ⟨e, he, hf₂⟩ := hs.unfill ha h₂
  obtain ⟨B, v, hm, hf₃⟩ := hs.fill he h₃
  rw [active_eq hb he ha hf₂ hm hf₃] at two
  refine ⟨B, v, hm, two, ?_⟩
  intro B' v' hm' hn
  obtain ⟨e', he', hf₃'⟩ := hs.unfill hm' h₃
  obtain ⟨A', w', ha', hf₂'⟩ := hs.fill he' h₂
  rw [← active_eq hb he' ha' hf₂' hm' hf₃'] at hn
  -- Translate uniqueness via equivalence of exterior sectors.
  exact (hs.same_iff h₃ hf₃ hf₃').mpr
    ((hs.same_iff h₂ hf₂ hf₂').mp (unique _ _ ha' hn))

-- Wrap the Opening theorem on the old filling.

private theorem old_filling_counts (hs : s.Hypotheses ρ ε) :
    VanishingCount s .old active₂ ∧ ActiveCountTwo s .old active₂ := by
  obtain ⟨op⟩ := hs.opening
  have hp := hs.rotationBundle .old
  have hj := (hs.glue .old).smooth_right
  constructor
  · intro A w ha t ht hne
    exact op.inactive hp.regular_bundle hj ht hne ha.regular_bundle ha.rot ha.charge ha.isMark
  · obtain ⟨A, w, hg, hr, hc, hm, two, unique⟩ := op.active hp.regular_bundle hj
    refine ⟨A, w, ⟨⟨hg, hr⟩, hc, hm⟩, two, ?_⟩
    intro A' w' ha hn
    exact unique _ _ ha.regular_bundle ha.rot ha.charge ha.isMark hn

/-! ## Partition on the new filling -/

private structure MarkedSector (s : CountTransfer) (B : Bundle (s.filling .new) SpinGaugeGroup) where
  angles : TorusAngles
  label : angles ∈ Slope.new.labels
  marking : DiskBundle → SpinGaugeGroup
  valid_marking : s.Mark .new B marking

namespace MarkedSector

variable {B : Bundle (s.filling .new) SpinGaugeGroup}

local notation "Q" => s.equation Slope.new
local notation "j₀" => Glue.right (s.glue Slope.new)
local notation "Ω" => Fredholm.SolutionSet Q B
local notation "R" => restriction j₀ B
local notation "fullN" => Fredholm.count Q B Set.univ

private def accepts (i : MarkedSector s B) : Configuration (s.filling .new) → Prop :=
  marked .new i.angles j₀ B i.marking (fun _ => True)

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
  obtain ⟨t, ht, g, hg, h⟩ := Label.mark_cover (i.smooth_restriction hs.compatible hc) hw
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
    i.accepts c ↔ Label.MarkedConfiguration .new i.angles (R i.marking c) :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

private theorem iff_same (hs : s.Compatible) (hsp : s.SectorConditions) (i k : MarkedSector s B)
    (he : i.angles = k.angles) (h : MarkedFillings.EquivalentMarkings j₀ B i.marking B k.marking) (c) (hc : Ω c) :
    i.accepts c ↔ k.accepts c := by
  rw [accepts_iff, accepts_iff, he, transition_acts_on_restriction hs i k c]
  exact (Label.mark_act_null (i.smooth_restriction hs hc)
    ((transition_is_gauge i k).of_le le_top) (transition_nullhomotopic hsp i k h)).symm

private theorem overlap (hs : s.Compatible) (c) (hc : Ω c) (i k : MarkedSector s B)
    (hi : i.accepts c) (hk : k.accepts c) (c') (hc' : Ω c') :
    i.accepts c' ↔ k.accepts c' := by
  have hg : Bundle.Gauge 1 1 1 (transition i k) := (transition_is_gauge i k).of_le le_top
  rw [accepts_iff] at hi hk
  rw [transition_acts_on_restriction hs i k c] at hk
  have hri := Slope.root_labels i.label
  have hrk := Slope.root_labels k.label
  have he : i.angles = k.angles := labels₃_unique i.label k.label
    (Label.isConj_of_mark hri hrk (i.smooth_restriction hs hc) hg hi hk)
  rw [← he] at hk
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

private theorem full_count (hs : s.Compatible) (hsp : s.SectorConditions) (i : MarkedSector s B) :
    s.markedCount .new i.angles B i.marking = some (fullN i.accepts) := by
  have cut := isOpenGaugeCondition_gaugeSubgroup (hs.glue .new).smooth_right i.valid_marking.regular_bundle i.valid_marking.isMark
  exact (Fredholm.count?_eq_some_iff _).mpr ⟨hsp.integral _ _ i.valid_marking _,
    Fredholm.count_congr_cut i.valid_marking.regular_bundle (i.regular_equation hs) cut (Fredholm.IsOpenGaugeCondition.univ _)
      (i.cut_eq hsp) i.accepts⟩

private theorem total_eq (hs : s.Hypotheses ρ ε) (hsp : s.SectorConditions) (i : MarkedSector s B)
    (unique : ∀ k : MarkedSector s B, fullN k.accepts ≠ 0 →
      ∀ c, Ω c → (i.accepts c ↔ k.accepts c)) :
    fullN (fun _ => True) = fullN i.accepts := by
  have hI : Fredholm.IsolatedLocus Q B Set.univ (fun _ => True) :=
    hs.endpoint.isolatedLocus B i.valid_marking.regular_bundle i.valid_marking.rot i.valid_marking.charge
  refine redundant_piece Ω accepts fullN i (fun h => Fredholm.count_congr h _) ?_
    (i.cover hs) (overlap hs.compatible) unique
  intro _ f hd he
  exact Fredholm.count_one_piece i.valid_marking.regular_bundle (i.regular_equation hs.compatible) (Fredholm.IsOpenGaugeCondition.univ _) hI
    (fun k => (f k).accepts) (fun k => (f k).isolatedLocus_accepts hs hsp)
    hd (fun c hc => ⟨fun _ => he c hc, fun _ => trivial⟩)

end MarkedSector

public theorem has_degree_two (hs : s.Hypotheses ρ ε) (hsp : s.SectorConditions) (hb : s.SectorLaw) :
    s.HasDegreeTwo := by
  obtain ⟨off₂, on₂⟩ := old_filling_counts hs
  have off₃ := vanishing_of_transfer hs.compatible hb off₂
  obtain ⟨B, v, hm, two, unique⟩ := active_count_two_of_transfer hs.compatible hb on₂
  let i : MarkedSector s B := ⟨active₃, active₃_mem, v, hm⟩
  refine ⟨B, hm.regular_bundle, hm.rot, hm.charge,
    (Fredholm.count?_eq_some_iff _).mpr ⟨hsp.integral _ _ hm _, ?_⟩⟩
  have full := i.full_count hs.compatible hsp
  change s.markedCount .new active₃ B v = _ at full
  rw [full] at two
  refine (i.total_eq hs hsp ?_).trans two
  -- Show any contributing piece is this one: it too uses the active
  -- label; hence its marking is equivalent.
  intro k hn
  have hn' : (s.markedCount .new k.angles B k.marking).getD 0 ≠ 0 := by
    rw [k.full_count hs.compatible hsp]; exact hn
  have ht : k.angles = active₃ :=
    Classical.byContradiction fun h => hn' (off₃ _ _ k.valid_marking _ k.label h)
  rw [ht] at hn'
  exact i.iff_same hs.compatible hsp k ht.symm (unique _ _ k.valid_marking hn')

end Yamabe.CountTransfer.SectorSum

end
end OAI

namespace OAI

public section

set_option autoImplicit false

namespace Yamabe.CountTransfer

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching

variable {s : CountTransfer} {ρ ε : ℝ}

/-- The transport bridge across the two surgeries implies a closed
absolute count of two on the new slope. -/
theorem Hypotheses.has_degree_two (hs : s.Hypotheses ρ ε) (hsp : s.SectorConditions)
    (hb : s.SectorLaw) : s.HasDegreeTwo :=
  SectorSum.has_degree_two hs hsp hb

end Yamabe.CountTransfer

end

end OAI
