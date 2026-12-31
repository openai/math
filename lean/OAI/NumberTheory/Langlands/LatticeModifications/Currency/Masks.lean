module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.LatticeModifications.Tartan.Horizon
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.Mesh
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.SbDist
import Mathlib.Topology.MetricSpace.Isometry

/-!
# From a mesh to all masks

Supplement for Exchange via chosen representatives. If the kernels are
explicit through given gauges on mesh cells, they can also be made explicit
through **the same gauges** on all submasks. Here we are dealing just with
`Swivel`, not rectangular approximation or other credentials.

Two ingredients:
* The locus of eligible cuts is closed. Having a representative
  with the movement property is an existence condition a priori. But
  its realization is forced: use unrotated transport (by `Swivel`). Thus eligibility
  is equivalent to (1) membership in the closed range of realization,
  (2) compatibility equations (the rotated transports).
* A submask is approximated by finite unions of cells.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Masks
open Pair
open scoped Ac

section closed

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Abel E]
  {F : AF S E} {A : Active F} {T : Store.{0}} {X Y X' Y' : S}

variable (d : Stored T A) (α : IsoA (F X') (F X)) (β : IsoA (F Y') (F Y))

/-- There is a passive cut matching `V` through the given gauges. -/
def Admits (V : Sb (X ⊗ₒ Y)) : Prop :=
  ∃ U, Swivel d α β (F.sub U) (F.sub V)

theorem admits_top : Admits d α β ⊤ := by
  refine ⟨⊤, ⟨fun m n _ => ?_⟩⟩
  rw [F.sub_top, F.sub_top, Mor.push_top]
  exact (A.mapIso (d.moveIso m α) (d.moveIso n β)).hom_epic.range

variable {d α β} {U U' : Sb (X' ⊗ₒ Y')} {V V' : Sb (X ⊗ₒ Y)}

theorem Admits.inf (hex : F.Exact) (h : Admits d α β V) (h' : Admits d α β V') :
    Admits d α β (V ⊓ V') := by
  obtain ⟨U, h⟩ := h
  obtain ⟨U', h'⟩ := h'
  refine ⟨U ⊓ U', ⟨fun m n hd => ?_⟩⟩
  have hm : (A.map (d.move m α.hom) (d.move n β.hom)).Monic :=
    (A.mapIso (d.moveIso m α) (d.moveIso n β)).hom_monic
  rw [hex.sub_inf, hex.sub_inf, hm.push_inf, h.test _ _ hd, h'.test _ _ hd]

private theorem pull (h : Swivel d α β (F.sub U) (F.sub V)) :
    (A.mapIso α β).hom.pull (F.sub V) = F.sub U := by
  rw [← h.transport]
  exact (A.mapIso α β).hom_monic.pull_push _

variable [Measured S] [Measured E]

omit [Tensor S] in
private theorem isometry_sub (hs : F.Scales 1) (Z : S) :
    Isometry (F.sub (X := Z)) :=
  Isometry.of_dist_eq fun s t => by rw [Sb.dist_eq, Sb.dist_eq, hs.sbDist_eq]

/-- In particular, when extending from selected masks to all masks,
previous choices on the selected masks are forced. -/
theorem unique (hs : F.Scales 1)
    (h : Swivel d α β (F.sub U) (F.sub V)) (h' : Swivel d α β (F.sub U') (F.sub V)) :
    U = U' :=
  (isometry_sub hs _).injective ((pull h).symm.trans (pull h'))

variable (d α β) [LengthComplete S]

theorem closed (hs : F.Scales 1) : IsClosed {V | Admits d α β V} := by
  let u := fun V => (A.mapIso α β).hom.pull (F.sub V)
  let g := fun m n => A.map (d.move m α.hom) (d.move n β.hom)
  have hu : Continuous u :=
    (A.mapIso α β).hom.continuous_pull.comp (isometry_sub hs _).continuous
  have he : {V | Admits d α β V} = (u ⁻¹' Set.range F.sub) ∩
      (⋂ m, ⋂ n, {V | (g m n).push (u V) = F.sub V}) := by
    ext V
    simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    constructor
    · rintro ⟨U,h⟩
      have hu' : u V = F.sub U := pull h
      exact ⟨⟨_, hu'.symm⟩, fun m n => by rw [hu']; exact h.push m n⟩
    · rintro ⟨⟨U,hU⟩,h⟩
      exact ⟨U, ⟨fun m n _ => by rw [hU]; exact h m n⟩⟩
  rw [he]
  exact ((isometry_sub hs _).isClosedEmbedding.isClosed_range.preimage hu).inter
    (isClosed_iInter fun m => isClosed_iInter fun n =>
      isClosed_eq ((g m n).continuous_push.comp hu) (isometry_sub hs _).continuous)

end closed

open Filter Set _root_.MeasureTheory _root_.Topology

section approx

variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}

-- Finite unions of cells approximate the submask from the inside.
-- Adapted from Tartan/Tail.cuff_limit.
private theorem unions [T1Space Z] [IsFiniteMeasureOnCompacts μ]
    {s ω : Jordan μ} {π : ℕ → Finpartition ω}
    (mesh : Tartan.Mesh π) (h : s ≤ ω) :
    ∃ f : ℕ → Finset (Jordan μ),
      (∀ n, ∀ a ∈ f n, ∃ k, a ∈ (π k).parts) ∧
      (∀ n, (f n).sup id ≤ s) ∧
      Tendsto (fun n => μ.real ↑(s \ (f n).sup id)) atTop (𝓝 0) := by
  classical
  let f (n : ℕ) := ((Finset.range n).biUnion fun k => (π k).parts).filter (· ≤ s)
  refine ⟨f, ?_, fun n => Finset.sup_le fun _ ha => (Finset.mem_filter.mp ha).2, ?_⟩
  · intro n a ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
    exact ⟨k, hk⟩
  let r (n) := s \ (f n).sup id
  have anti : Antitone (fun n => (r n : Set Z)) := by
    intro m n le
    change r n ≤ r m
    exact sdiff_le_sdiff le_rfl (Finset.sup_mono <| Finset.filter_subset_filter _
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono le)))
  have null : μ (⋂ n, (r n : Set Z)) = 0 := by
    apply measure_mono_null _ s.isJordan.null
    intro x hx
    have all (n) : x ∈ s ∧ x ∉ (f n).sup id := mem_iInter.mp hx n
    refine ⟨subset_closure (all 0).1, fun hi => ?_⟩
    obtain ⟨n, hn⟩ := (mesh.localizes (mem_interior_iff_mem_nhds.mp hi)).exists
    obtain ⟨a, ⟨ha, hxa⟩, -⟩ := Jordan.mem_part (π n) (h (all n).1)
    have ha' : a ∈ f (n + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega), ha⟩,
        hn a ha hxa⟩
    exact (all (n + 1)).2 ((Jordan.mem_finsetSup x _ id).mpr ⟨_, ha', hxa⟩)
  have t := tendsto_measure_iInter_atTop
    (fun n => (r n).measurableSet.nullMeasurableSet) anti ⟨0, (r 0).finite⟩
  rw [null] at t
  have u := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  rw [ENNReal.toReal_zero] at u
  exact u

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] {x : Hall S} {y : Hall S}
  {D : Deal x y (Jordan μ)} {bank : Bank S}

omit [Tensor S] in
private lemma bound {X : S} (A B : Sb X) :
    dist B (B ⊓ A) ≤ len S A.quot := by
  rw [dist_comm, Sb.dist_eq]
  have h := (len S).sbDist_inf_right A ⊤ B
  rw [inf_top_eq, (len S).sbDist_of_le le_top, Length.sb_top,
    ← (len S).sb_add_quot A, add_sub_cancel_left] at h
  exact h

private lemma approx (g : D.Good bank) (m : Tartan.Metered D) (i j)
    {s : Jordan μ} (b : ℕ → Jordan μ) (le : ∀ n, b n ≤ s)
    (lim : Tendsto (fun n => μ.real ↑(s \ b n)) atTop (𝓝 0)) :
    Tendsto (fun n => D.ker i j (b n)) atTop (𝓝 (D.ker i j s)) := by
  obtain ⟨c, hc⟩ := m i j
  have t : Tendsto (fun n => μ.real ↑(s \ b n) * c) atTop (𝓝 0) := by
    simpa only [zero_mul] using lim.mul_const c
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun n => dist_nonneg) _ t
  intro n
  have e : D.ker i j (b n) ⊓ D.ker i j (s \ b n) = D.ker i j s := by
    rw [← g.toProper.sup, sup_sdiff_cancel_right (le n)]
  rw [← e]
  by_cases he : s \ b n = ⊥
  · simp [he, g.toProper.bot]
  refine (bound ..).trans (le_trans ?_ ((le_abs_self _).trans (hc (s \ b n))))
  have p := sub_nonneg.mp (g.deficit_nonneg i j (.indiscrete he))
  rw [show (Finpartition.indiscrete he).parts = {s \ b n} from rfl,
    Finset.sum_singleton] at p
  exact p

variable [LengthComplete S] {E : Ac.{0}} [Abel E] [Measured E]
  [T1Space Z] [IsFiniteMeasureOnCompacts μ]

theorem award {F : AF S E} {A : Active F} {T : Store.{0}}
    (g : D.Good bank) (m : Tartan.Metered D) (hs : F.Scales 1)
    {i j} {X Y : S} {α : IsoA (F X) (F (x.wire i))} {β : IsoA (F Y) (F (y.wire j))}
    {d : Stored T A}
    {s ω : Jordan μ} {π : ℕ → Finpartition ω} (mesh : Tartan.Mesh π)
    (cells : ∀ n, ∀ a ∈ (π n).parts, Admits d α β (D.ker i j a)) (le : s ≤ ω) :
    ∃! V, Swivel d α β (F.sub V) (F.sub (D.ker i j s)) := by
  obtain ⟨f, hf, hle, lim⟩ := unions mesh le
  have h : Admits d α β (D.ker i j s) := by
    apply (closed d α β hs).mem_of_tendsto (approx g m i j _ hle lim)
    refine .of_forall fun n => ?_
    apply Finset.sup_induction (p := fun a => Admits d α β (D.ker i j a))
    · rw [g.toProper.bot]
      exact admits_top ..
    · intro a ha b hb
      rw [g.toProper.sup]
      exact ha.inf hs.exact hb
    · intro a ha
      obtain ⟨k, hk⟩ := hf n a ha
      exact cells k a hk
  obtain ⟨V, h⟩ := h
  exact ⟨V, h, fun _ hh => unique hs hh h⟩

end approx

open DG ArithmeticIntersections Arith Supply Solo Pair.Illum Exchange Exchange.Borealis Plaza

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
    {I : Type} {W : Palace S} {U : UFrame I} (H : Plaza.Station W U)
    (C : Worth.Patch S) {c : Seal.Mode} {e : H.spool} (x : H.X c e) (y : H.Y c e)

local notation "D" => H.dealAt C.area y x
local notation "F" => H.star.see U

theorem metered : Tartan.Metered D := by
  -- As Tartan/Horizon.gauge
  have b (r : ℝ) :
      ∃ c : ℝ, ∀ a, |C.area a * r| ≤ (Offset.Haar S.n k S.b).real a * c := by
    refine ⟨|r|, fun a => ?_⟩
    rw [abs_mul, abs_of_nonneg (C.area_nonneg a)]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (C.crop_le a) a.finite) (abs_nonneg _)
  exact fun _ _ => b _

/-- It is enough to have the cuts on cells of one mesh. -/
theorem vertex [U.CI] (g : (D).Good H.bank)
    {i : x.hall.ix} {j : y.hall.ix} {X Y : H.star.A U}
    {α : IsoA (F X) (F (x.hall.wire i))} {β : IsoA (F Y) (F (y.hall.wire j))}
    {s ω : Anchor.Plaque S} {π : ℕ → Finpartition ω} (mesh : Tartan.Mesh π)
    (cells : ∀ n, ∀ a ∈ (π n).parts,
      ∃ V, Swivel e.toEcho.d α β ((F).sub V) ((F).sub ((D).swap.ker i j a)))
    (le : s ≤ ω) :
    ∃! V, Swivel e.toEcho.d α β ((F).sub V) ((F).sub ((D).swap.ker i j s)) :=
  award g.swap (fun i' j' => metered H C x y j' i') e.toEcho.scales mesh cells le

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Masks
