module

public import OAI.NumberTheory.Langlands.WireSys.Rigid
import OAI.NumberTheory.Langlands.CocycleBalance
import OAI.MeasureTheory.Langlands.BorelSections
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-!
# Reducing a cocycle to one passing the rigidity test

If rigidity fails, we find a continuous nonconstant observable all of whose
translates are downstairs. The label giving their joint record is then also
downstairs. We normalize the splitting using any Borel section of this record
and thus reduce to the subgroup preserving the observable. The cocycle
remains balanced for the smaller group. Cf. P2 `fc:C:unary`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands
open scoped Ac
open _root_.MeasureTheory Set Meter

attribute [local instance 90] polishSpace_of_lc

namespace Reduction

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C}
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]


open TopologicalSpace

def periods (c : G → ℝ) : Subgroup G where
  carrier := {g | ∀ a, c (a * g) = c a}
  one_mem' a := by rw [mul_one]
  mul_mem' hg hh a := by rw [← mul_assoc, hh _, hg _]
  inv_mem' {g} hg a := (hg (a * g⁻¹)).symm.trans (by rw [inv_mul_cancel_right])

omit [MeasurableSpace G] [BorelSpace G] in
theorem periods_closed {c : G → ℝ} (hc : Continuous c) :
    IsClosed (periods c : Set G) := by
  change IsClosed {g | ∀ a, c (a * g) = c a}
  rw [ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const

omit [TopologicalSpace G] [IsCompactLie G] [MeasurableSpace G] [BorelSpace G] in
theorem periods_proper {c : G → ℝ} {x y} (h : c x ≠ c y) : ¬ ∀ g, g ∈ periods c :=
  fun ht ↦ h (by simpa only [mul_inv_cancel_left] using ht (y⁻¹ * x) y)

def record (c : G → ℝ) (g : G) (n : ℕ) : ℝ :=
  c (denseSeq G n * g)

omit [MeasurableSpace G] [BorelSpace G] in
theorem record_cont {c : G → ℝ} (hc : Continuous c) : Continuous (record c) :=
  continuous_pi fun _ ↦ hc.comp (continuous_const.mul continuous_id)

omit [MeasurableSpace G] [BorelSpace G] in
theorem periods_of_record {c : G → ℝ} (hc : Continuous c) {g h : G}
    (he : record c g = record c h) : g⁻¹ * h ∈ periods c := by
  have hx : (fun a ↦ c (a * g)) = fun a ↦ c (a * h) :=
    (denseRange_denseSeq G).equalizer (by fun_prop) (by fun_prop) he
  intro a
  simpa only [inv_mul_cancel_right, mul_assoc, inv_mul_cancel, mul_one] using
    (congrFun hx (a * g⁻¹)).symm

variable [S.Attained]

theorem observable_base
    (f : S.Emb T) (u : T.Label X G) {c : G → ℝ} (hc : Continuous c)
    (h : ∀ a, f.range.HasLabel (u.map (fun g ↦ c (a * g))
      (hc.measurable.comp (measurable_id.const_mul _)))) :
    f.range.HasLabel (u.map (record c) (record_cont hc).measurable) := by
  apply all_cell_of_generateFrom _ MeasurableSpace.pi_eq_generateFrom_projections.symm _
    (isometry_iff_dist_eq.mpr f.dist_app).isClosedEmbedding.isClosed_range
    f.range.bot f.range.top f.range.sup f.range.inf
  rintro _ ⟨n, D, hD, rfl⟩
  have hr {A} (hA : MeasurableSet A) :
      f.range.mem ((u.map (record c) (record_cont hc).measurable).cell ((fun x ↦ x n) ⁻¹' A)) := by
    have hx := h (denseSeq G n) A
    rw [cell_map _ hA] at hx
    rw [cell_map _ (measurable_pi_apply n hA)]
    exact hx
  exact ⟨hr hD, hr hD.compl⟩

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsCompactLie H]
  [MeasurableSpace H] [BorelSpace H] (i : H →* G)

theorem haar_map {k : G → H} (mk : Measurable k)
    (hk : ∀ g h, k (g * i h) = k g * h) :
    (haarProb G).map k = haarProb H := by
  have : ((haarProb G).map k).IsMulRightInvariant := by
    constructor
    intro h
    rw [Measure.map_map (measurable_mul_const h) mk,
      show (· * h) ∘ k = k ∘ (· * i h) from funext fun g ↦ (hk g h).symm,
      ← Measure.map_map mk (measurable_mul_const _), map_mul_right_eq_self]
  have : IsProbabilityMeasure ((haarProb G).map k) :=
    (Measure.isProbabilityMeasure_map_iff mk.aemeasurable).mpr inferInstance
  exact eq_haarProb_of_right _

variable [S.Independent] [T.Independent] [T.Attained]

omit [S.Independent] in
theorem descend (hi : MeasurableEmbedding i) (hX : 0 < S.mass X)
    (r : S.Label (X ⊗ₒ X) G) (f : S.Emb T) (v : T.Label X H)
    (he : f.label r = (v.map i hi.measurable).edge) (hv : v.law = haarProb H) :
    ∃ q : S.Label (X ⊗ₒ X) H, S.Balanced X q ∧ S.BundleEquiv X r X q := by
  rw [← map_edge] at he
  have h : ∀ᵐ x ∂r.measure, x ∈ range i := by
    rw [← f.measure_label r, he, measure_map]
    exact ae_map_mem_range hi.measurableSet_range hi.measurable.aemeasurable
  obtain ⟨q, rfl⟩ := exists_map hi h
  rw [Emb.label, push_map] at he
  have hs : T.Splits X (f.label q) v := map_injective hi he
  exact ⟨q, f.label_balanced.mp (hs.balanced ((f.mass_eq X) ▸ hX) hv),
    BundleEquiv.symm (BundleEquiv.map hX i hi)⟩

theorem normalize (hi : MeasurableEmbedding i)
    (k : G → H) (mk : Measurable k) (hk : ∀ g h, k (g * i h) = k g * h)
    (b : G → G) (mb : Measurable b) (he : ∀ g, b g * g = i (k g))
    {p : S.Label (X ⊗ₒ X) G} (hp : S.Balanced X p)
    (f : S.Emb T) {u : T.Label X G} (hu : T.Splits X (f.label p) u)
    (hb : f.range.HasLabel (u.map b mb)) :
    ∃ q : S.Label (X ⊗ₒ X) H, S.Balanced X q ∧ S.BundleEquiv X p X q := by
  obtain ⟨a, ha⟩ := f.hasLabel_range.mp hb
  have hc : (u.map b mb).Commute u := u.commute_self.map_left b mb
  have hg : p.Gaugeable a a := by
    rw [← f.label_gaugeable, ha, show f.label p = u.edge from hu]
    exact gaugeable_cross hc hc
  have he' : f.label (p.gauge a a) = ((u.map k mk).map i hi.measurable).edge := by
    have hx : u.map b mb * u = (u.map k mk).map i hi.measurable :=
      ((u.read_map ..).mul u.read_self).eq ((u.read_map ..).map ..)
        (Filter.Eventually.of_forall he)
    rw [f.label_gauge hg, ha, show f.label p = u.cross u from hu,
      gauge_cross hc hc, hx]
  have hv : (u.map k mk).law = haarProb H := by
    rw [law_map, (hp.emb f).law_splits hu]
    exact haar_map i mk hk
  obtain ⟨q, hq, eq⟩ := descend i hi hp.pos _ f _ he' hv
  exact ⟨q, hq, BundleEquiv.trans (BundleEquiv.gauge hp.pos hg) eq⟩

end

variable [S.Independent]

theorem of_minimal {p : S.Label (X ⊗ₒ X) G} (hp : S.Balanced X p)
    (hmin : ∀ (K : Subgroup G) [IsClosed (K : Set G)] (q : S.Label (X ⊗ₒ X) K),
      S.Balanced X q → S.BundleEquiv X p X q → ∀ g, g ∈ K) :
    S.Rigid X p := by
  intro T _ _ f u hu c hc h x y
  by_contra hn
  let K := periods c
  have : IsClosed (K : Set G) := periods_closed hc
  obtain ⟨s, ms, hs⟩ := measurable_section (record_cont hc)
  let b : G → G := fun g ↦ (s (record c g))⁻¹
  let k : G → K := fun g ↦ ⟨b g * g, periods_of_record hc (hs g)⟩
  have mb : Measurable b := (ms.comp (record_cont hc).measurable).inv
  have mk : Measurable k := (mb.mul measurable_id).subtype_mk
  have hk (g : G) (a : K) : k (g * K.subtype a) = k g * a := by
    have hr : record c (g * a) = record c g := by
      funext n
      rw [record, record, ← mul_assoc]
      exact a.property _
    apply Subtype.ext
    change (s (record c (g * a)))⁻¹ * (g * a) = _ * g * a
    rw [hr, ← mul_assoc]
  have hb : f.range.HasLabel (u.map b mb) := by
    have hx := (observable_base f u hc h).map _ ms.inv
    rw [map_map] at hx
    exact hx
  have hi : MeasurableEmbedding K.subtype :=
    .subtype_coe (periods_closed hc).measurableSet
  obtain ⟨q, hq, eq⟩ := normalize K.subtype hi k mk hk b mb (fun _ ↦ rfl) hp f hu hb
  exact periods_proper hn (hmin K q hq eq)

def image {H : Type} [Group H] [TopologicalSpace H] [CompactSpace H]
    (i : H →* G) (hi : Continuous i) : ClosedSubgroup G :=
  ⟨i.range, (isCompact_range hi).isClosed⟩

end Reduction
open Reduction

/-- Reduction to a cocycle passing the rigidity test. -/
public theorem Balanced.exists_rigid
    {C : Ac} [Tensor C] {S : WireSys C} [S.Independent] [S.Attained] {X : C}
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] [WellFoundedLT (ClosedSubgroup G)]
    {p : S.Label (X ⊗ₒ X) G} (hp : S.Balanced X p) :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsCompactLie H)
      (_ : MeasurableSpace H) (_ : BorelSpace H) (q : S.Label (X ⊗ₒ X) H),
      S.Balanced X q ∧ S.Rigid X q ∧ S.BundleEquiv X p X q := by
  let A : Set (ClosedSubgroup G) := {L |
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsCompactLie H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (i : H →* G) (hi : Continuous i) (q : S.Label (X ⊗ₒ X) H),
      Function.Injective i ∧ Reduction.image i hi = L ∧ S.Balanced X q ∧ S.BundleEquiv X p X q}
  have hA : A.Nonempty :=
    ⟨_, G, _, _, inferInstance, _, inferInstance, MonoidHom.id G, continuous_id, p,
      fun _ _ h ↦ h, rfl, hp, BundleEquiv.refl _⟩
  obtain ⟨_, ⟨H, _, _, _, _, _, i, hi, q, inj, rfl, hq, eq⟩, min⟩ := wellFounded_lt.has_min A hA
  refine ⟨H, _, _, inferInstance, _, inferInstance, q, hq, of_minimal hq ?_, eq⟩
  intro K _ r hr er x
  let j := i.comp K.subtype
  have hj : Continuous j := hi.comp continuous_subtype_val
  have hA' : Reduction.image j hj ∈ A :=
    ⟨K, _, _, inferInstance, _, inferInstance, j, hj, r, inj.comp Subtype.val_injective, rfl, hr,
      BundleEquiv.trans eq er⟩
  have hl : Reduction.image j hj ≤ Reduction.image i hi := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  have hl' : Reduction.image i hi ≤ Reduction.image j hj :=
    of_not_not (fun hn ↦ min _ hA' (lt_of_le_not_ge hl hn))
  have hx : i x ∈ Reduction.image j hj := hl' ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  exact (inj (show i y = i x from hy)) ▸ y.property

end OAI.NumberTheory.Langlands.WireSys
