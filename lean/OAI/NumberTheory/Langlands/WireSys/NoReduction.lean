module

public import OAI.NumberTheory.Langlands.WireSys.JointTuple
public import OAI.NumberTheory.Langlands.WireSys.Compact
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.ConnectorSplitting
import Mathlib.Topology.Algebra.ProperAction.Basic
import OAI.MeasureTheory.Langlands.BorelSections
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.CocycleBalance

/-! No balanced proper reduction (`fc:C:effective`).
Unlike our internal rigidity property this tests only downstairs labels.
We spell out jointness on **all** tuples, by joint readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands
open scoped Ac
open Meter _root_.MeasureTheory

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C}
  {G : Type} [Group G] [MeasurableSpace G]

abbrev Off (I : Type) := { ij : I × I // ij.1 ≠ ij.2 }

/-- The cocycle p is jointly expressed as `pᵢⱼ = αᵢ qᵢⱼ αⱼ⁻¹`. -/
def JointGauge (p : S.Label (X ⊗ₒ X) G) (α : S.Label X G)
    {H : Subgroup G} (q : S.Label (X ⊗ₒ X) H) : Prop :=
  ∀ Z : Ctx Unit,
    let L := fun _ : Unit => X
    ∃ m : S.Label (Z.eval L) ((Z.pos → G) × (Off Z.pos → H)),
      (∀ i, m.Read (α.place (.leaf Z i) L) (fun y => y.1 i)) ∧
      ∀ (i j : Z.pos) (hij : i ≠ j),
        m.Read (q.place (pairAt hij) L) (fun y => y.2 ⟨(i,j), hij⟩) ∧
        m.Read (p.place (pairAt hij) L)
          (fun y => y.1 i * (y.2 ⟨(i,j), hij⟩ : G) * (y.1 j)⁻¹)

section
variable [TopologicalSpace G] [IsCompactLie G] [BorelSpace G]

def NoReduction (p : S.Label (X ⊗ₒ X) G) : Prop :=
  ∀ (H : Subgroup G) [IsClosed (H : Set G)] (α : S.Label X G)
    (q : S.Label (X ⊗ₒ X) H), S.Balanced X q → JointGauge p α q → ∀ g : G, g ∈ H

end

private theorem emb_read {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (f : S.Emb T) {m : S.Label X A} {a : S.Label X B} {F : A → B}
    (h : (f.label m).Read (f.label a) F) : m.Read a F :=
  ⟨h.measurable, f.label_injective ((push_map _ _ _ _).trans h.map_eq)⟩

private theorem in_pi {I A : Type} [MeasurableSpace A]
    {m : S.Label X (I → A)} {U : S.Sub} [U.sys.Complete]
    (h : ∀ i, U.HasLabel (m.marginal i)) : U.HasLabel m := by
  apply Sub.hasLabel_of_generateFrom Meter.generateFrom_pi_coords
  rintro _ ⟨i, t, ht, rfl⟩
  rw [← (m.read_marginal i).cell_eq ht, ← Set.preimage_compl,
    ← (m.read_marginal i).cell_eq ht.compl]
  exact ⟨h i _, h i _⟩

private theorem in_prod {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {m : S.Label X (A × B)} {U : S.Sub} [U.sys.Complete]
    (h : U.HasLabel m.fst) (k : U.HasLabel m.snd) : U.HasLabel m := by
  apply Sub.hasLabel_of_generateFrom Meter.generateFrom_prod_cylinders
  rintro _ (⟨_, hs, rfl⟩|⟨_, hs, rfl⟩)
  · rw [← m.read_fst.cell_eq hs, ← Set.preimage_compl, ← m.read_fst.cell_eq hs.compl]
    exact ⟨h _, h _⟩
  · rw [← m.read_snd.cell_eq hs, ← Set.preimage_compl, ← m.read_snd.cell_eq hs.compl]
    exact ⟨k _, k _⟩

private theorem reflect_joint [S.Attained] [T.Attained] (f : S.Emb T)
    {p : S.Label (X ⊗ₒ X) G} {α : S.Label X G}
    {H : Subgroup G} {q : S.Label (X ⊗ₒ X) H}
    (h : JointGauge (f.label p) (f.label α) (f.label q)) :
    JointGauge p α q := by
  intro Z L
  obtain ⟨m, ha, hb⟩ := h Z
  have hm : f.range.HasLabel m := by
    have := f.attainClosed_range.attained
    apply in_prod
    · apply in_pi
      intro i
      rw [(m.read_fst.marginal i).eq (ha i) .rfl]
      exact f.hasLabel_range.mpr ⟨_, f.label_place _ _ _⟩
    · apply in_pi
      rintro ⟨⟨i,j⟩,hij⟩
      rw [(m.read_snd.marginal _).eq (hb i j hij).1 .rfl]
      exact f.hasLabel_range.mpr ⟨_, f.label_place _ _ _⟩
  obtain ⟨m, rfl⟩ := f.hasLabel_range.mp hm
  refine ⟨m, fun i => emb_read f ?_, fun i j hij => ⟨emb_read f ?_, emb_read f ?_⟩⟩
  · rw [Emb.label_place]; exact ha i
  · rw [Emb.label_place]; exact (hb i j hij).1
  · rw [Emb.label_place]; exact (hb i j hij).2

attribute [local instance 90] polishSpace_of_lc

variable [TopologicalSpace G] [IsCompactLie G] [BorelSpace G]

private theorem iid [T.Independent] [T.Complete]
    (u : T.Label X G) {H : Subgroup G} [IsClosed (H : Set G)]
    (k : G → H) (mk : Measurable k) (c : G → G) (mc : Measurable c)
    (eq : ∀ g, c g * (k g : G) = g) :
    JointGauge u.edge (u.map c mc) (u.map k mk).edge := by
  intro Z L
  obtain ⟨m, r, t⟩ := (show T.Splits X u.edge u from rfl).readings Z
  let P : (Z.pos → G) → (Z.pos → G) × (Off Z.pos → H) :=
    fun x => (fun i => c (x i), fun ij => k (x ij.val.1) * (k (x ij.val.2))⁻¹)
  have mp : Measurable P := by unfold P; fun_prop
  refine ⟨m.map P mp, fun i => ⟨by fun_prop, ?_⟩, ?_⟩
  · rw [map_map, place, push_map]
    exact ((r i).map c mc).map_eq
  intro i j hij
  constructor
  · refine ⟨by fun_prop, ?_⟩
    rw [map_map]
    let v := u.map k mk
    have ri (i) : m.Read (v.place (.leaf Z i) L) (fun x => k (x i)) := by
      rw [place, push_map]
      exact (r i).map k mk
    have w := (v.hasMul_cross v).push (T.rankPlace (pairAt hij) L)
    rw [push_inv] at w
    change ((v.cyl X).place (pairAt hij) L).HasMul
      ((v.lcyl X).place (pairAt hij) L)⁻¹ _ at w
    erw [place_join_left, place_join_right] at w
    exact (w.read (ri i) (ri j).inv).map_eq
  · refine ⟨by fun_prop, ?_⟩
    rw [map_map]
    apply (m.read_map ..).eq (t i j hij) (Filter.Eventually.of_forall fun x => ?_)
    change c (x i) * ((k (x i) * (k (x j))⁻¹ : H) : G) * _ = _
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, eq, mul_assoc,
      ← mul_inv_rev, eq]

private theorem haar {H : Subgroup G} [IsClosed (H : Set G)]
    {k : G → H} (mk : Measurable k)
    (hk : ∀ g (h : H), k (g * h) = k g * h) :
    (haarProb G).map k = haarProb H := by
  have : ((haarProb G).map k).IsMulRightInvariant := by
    constructor
    intro h
    rw [Measure.map_map (measurable_mul_const h) mk,
      show (· * h) ∘ k = k ∘ (· * (h : G)) from funext fun g => (hk g h).symm,
      ← Measure.map_map mk (measurable_mul_const _), map_mul_right_eq_self]
  have := (Measure.isProbabilityMeasure_map_iff (μ := haarProb G) mk.aemeasurable).mpr inferInstance
  exact eq_haarProb_of_right _

variable [S.Attained] [T.Attained] [S.Independent] [T.Independent]

/-- Efficacity excludes descent of a proper coset reading.
Cf. `Reduction.normalize`, but extracting an actual joint expression. -/
theorem NoReduction.of_coset {p : S.Label (X ⊗ₒ X) G}
    (h : NoReduction p) (hp : S.Balanced X p) (f : S.Emb T)
    {u : T.Label X G} (hu : T.Splits X (f.label p) u)
    (H : Subgroup G) [IsClosed (H : Set G)]
    (c : G → G) (mc : Measurable c)
    (rep : ∀ g, (c g)⁻¹ * g ∈ H) (inv : ∀ g (z : H), c (g * z) = c g)
    (hb : f.range.HasLabel (u.map c mc)) : ∀ g : G, g ∈ H := by
  let k : G → H := fun g => ⟨_, rep g⟩
  have mk : Measurable k := (mc.inv.mul measurable_id).subtype_mk
  have hk (g : G) (z : H) : k (g * z) = k g * z := by
    apply Subtype.ext
    change (c (g * z))⁻¹ * (g * z) = (c g)⁻¹ * g * (z : G)
    rw [inv, mul_assoc]
  let v := u.map k mk
  have hv : v.law = haarProb H := by
    rw [law_map, (hp.emb f).law_splits hu, haar mk hk]

  obtain ⟨a, ha⟩ := f.hasLabel_range.mp hb
  have bi : f.label a⁻¹ = (u.map c mc)⁻¹ := by rw [Emb.label, push_inv]; exact congrArg _ ha
  have hc : ((u.map c mc)⁻¹).Commute u := u.commute_self.map_left c mc |>.map_left _ _
  have hg : p.Gaugeable a⁻¹ a⁻¹ := by
    rw [← f.label_gaugeable, bi, show f.label p = u.edge from hu]
    exact gaugeable_cross hc hc
  have hi : MeasurableEmbedding H.subtype :=
    .subtype_coe (‹IsClosed _›).measurableSet
  have he : f.label (p.gauge a⁻¹ a⁻¹) = v.edge.map H.subtype hi.measurable := by
    have hx : (u.map c mc)⁻¹ * u = v.map H.subtype hi.measurable :=
      ((u.read_map c mc).inv.mul u.read_self).eq ((u.read_map k mk).map ..) .rfl
    rw [f.label_gauge hg, bi, show f.label p = u.cross u from hu,
      gauge_cross hc hc, hx, map_edge]
  have hm : ∀ᵐ x ∂(p.gauge a⁻¹ a⁻¹).measure, x ∈ Set.range H.subtype := by
    rw [← f.measure_label _, he, measure_map]
    exact ae_map_mem_range hi.measurableSet_range hi.measurable.aemeasurable
  obtain ⟨q, hq⟩ := exists_map hi hm
  rw [← hq, Emb.label, push_map] at he
  have hs : T.Splits X (f.label q) v := map_injective hi he

  apply h H a q
  · exact f.label_balanced.mp (hs.balanced ((f.mass_eq X) ▸ hp.pos) hv)
  · apply reflect_joint f
    rw [ha, show f.label q = v.edge from hs, show f.label p = u.edge from hu]
    exact iid u k mk c mc (fun g => mul_inv_cancel_left _ _)

theorem NoReduction.of_cross {Y : C} {p : S.Label (X ⊗ₒ X) G}
    (h : NoReduction p) (hp : S.Balanced X p) (f : S.Emb T)
    {u : T.Label X G} (hu : T.Splits X (f.label p) u)
    {v : T.Label Y G} (mix : f.range.HasLabel (u.cross v))
    (hy : 0 < T.mass Y)
    (H : Subgroup G) [IsClosed (H : Set G)]
    (hb : ∀ (c : G → G) (mc : Measurable c),
      (∀ g (z : H), c (g * z) = c g) → f.range.HasLabel (v.map c mc)) :
    ∀ g : G, g ∈ H := by
  borelize (G ⧸ H)
  obtain ⟨s, ms, hs⟩ := measurable_section (QuotientGroup.continuous_mk (N := H))
  let c : G → G := fun g => s (QuotientGroup.mk g)
  have mc : Measurable c := ms.comp QuotientGroup.continuous_mk.measurable
  have rep (g) : (c g)⁻¹ * g ∈ H := QuotientGroup.eq.mp (hs g)
  have inv (g) (z : H) : c (g * z) = c g :=
    congrArg s (QuotientGroup.eq.mpr (by simp) : (g : G ⧸ H) = _).symm
  have id (g w : G) : c (g * w) = c (g * c w) := by
    have e := inv (g * c w) ⟨_, rep w⟩
    simpa [mul_assoc] using e
  apply h.of_coset hp f hu H c mc rep inv
  have := f.attainClosed_range.attained
  refine Sub.hasLabel_of_cyl ?_ hy
  have w := u.cross_hasMul v
  have e : ((u.map c mc).cyl Y) =
      (u.cross v * (v.lcyl X).map c mc).map c mc := by
    rw [cyl, push_map]
    have a := w.joint.left
    have b := w.joint.right
    exact ((w.read a b).map c mc).eq ((a.mul (b.map c mc)).map c mc)
      (Filter.Eventually.of_forall fun _ => id _ _)
  rw [e]
  have hy' := (hb c mc inv).lcyl X
  rw [lcyl, push_map] at hy'
  exact (mix.mul hy' (w.joint.map_right c mc)).map c mc

end OAI.NumberTheory.Langlands.WireSys
