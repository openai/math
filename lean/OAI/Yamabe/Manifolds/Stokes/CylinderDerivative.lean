module

public import OAI.Yamabe.Manifolds.Orientation.ClosedStokes
public import OAI.Yamabe.Manifolds.Form.Pullback
public import OAI.Yamabe.Manifolds.BundleTangentProduct
import OAI.Yamabe.Manifolds.Alternating.Leibniz

namespace OAI

/-!
# Differentiating forms on a cylinder

Cartan's formula for the time derivative. We also use Stokes
without boundary to remove the exact term in slice integrals.
-/

public section
noncomputable section

set_option maxSynthPendingDepth 8

open Set Filter Topology Function
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Stokes

universe u v
venues.{u, v} Y F

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

abbrev contract (ω : Form (ℝ × Y) V (n + 1)) : Form (ℝ × Y) V n :=
  fun z => Alternating.contract (1, 0) (ω z)

variable {s : Set (ℝ × Y)}

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private lemma toContinuousMap_contract (ω : Form (ℝ × Y) V (n + 1)) (z : ℝ × Y) :
    (contract ω).toContinuousMap z =ᶠ[𝓝[s] z] fun w => Alternating.contract (1, 0) (ω.toContinuousMap z w) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (chartSource_mem z)] with w hw
  have eq : (tangentBundle (ℝ × Y)).frame z w (1, 0) = (1, 0) := by
    rw [tangentBundle_frame_prod hw, tangentBundle_self]
    exact Prod.ext rfl (map_zero ((tangentBundle Y).frame z.2 w.2))
  unfold Form.toContinuousMap
  rw [Alternating.contract_pull, ContinuousLinearEquiv.coe_coe, eq]

open Bundle

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma contract_reg {ω : Form (ℝ × Y) V (n + 1)} {k : ℕ∞}
    (h : (forms 1 (n + 1)).SmoothSectionOn k ω s) :
    (forms 1 n).SmoothSectionOn k (contract ω) s := by
  intro z hz
  rw [smoothSectionWithin_forms_one_iff]
  exact (smoothWithin_const.alt_contract (smoothSectionWithin_forms_one_iff.mp (h z hz))).congr_of_eventuallyEq_of_mem
    (toContinuousMap_contract ω z) hz

def rate (ω : Form (ℝ × Y) V n) (s : Set (ℝ × Y)) (z : ℝ × Y) :=
  diffWithin (ω.toContinuousMap z) s z (1, 0)

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private lemma cartan {ω : Form (ℝ × Y) V (n + 1)}
    (h : (forms 1 (n + 1)).SmoothSectionOn 1 ω s) (hs : UniqueDiffOnLeaves s) {z : ℝ × Y} (hz : z ∈ s) :
    rate ω s z = contract (exteriorDerivativeWithin ω s) z + exteriorDerivativeWithin (contract ω) s z := by
  let L : Alternating (ℝ × F) V (n + 1) →L[ℝ] Alternating (ℝ × F) V n := Alternating.contractL (1, 0)
  have eq : diffWithin ((contract ω).toContinuousMap z) s z = L ∘L diffWithin (ω.toContinuousMap z) s z := by
    rw [diffWithin_congr hz (toContinuousMap_contract ω z)]
    exact diffWithin_eq (hs.uniqueDiffWithinLeaf hz) (L.hasFDerivAt.comp_hasFDerivWithinAt _
      (smoothSectionWithin_forms_one_iff.mp (h z hz)).hasFDerivWithinAt_inChart)
  rw [← sub_eq_iff_eq_add, exteriorDerivativeWithin_eq (contract ω), eq]
  exact (Alternating.contract_alternatingUncurry _ _).symm

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma exteriorDerivative_reg {ω : Form (ℝ × Y) V n} (h : (forms 1 n).SmoothSectionOn 1 ω s)
    (hs : UniqueDiffOnLeaves s) :
    (forms 1 (n + 1)).SmoothSectionOn 0 (exteriorDerivativeWithin ω s) s :=
  fun z hz => SmoothSectionWithin.exteriorDerivativeWithin (h z hz) hz hs

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma rate_reg {ω : Form (ℝ × Y) V n}
    (h : (forms 1 n).SmoothSectionOn 1 ω s) (hs : UniqueDiffOnLeaves s) :
    (forms 1 n).SmoothSectionOn 0 (rate ω s) s := by
  have h₁ := contract_reg (exteriorDerivative_reg h hs)
  cases n with
  | zero =>
    rwa [show rate ω s = contract (exteriorDerivativeWithin ω s) from funext fun z => (Alternating.contract_alternatingUncurry_zero _ _).symm]
  | succ n =>
    exact (h₁.add (exteriorDerivative_reg (contract_reg h) hs)).congr fun z hz => cartan h hs hz

abbrev slab (s : Set ℝ) : Set (ℝ × Y) := s ×ˢ univ

variable {r : Set ℝ} {ω : Form (ℝ × Y) V n} {t : ℝ}

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma rate_deriv (h : (forms 1 n).SmoothSectionOn 1 ω (slab r)) (hr : UniqueDiffOnLeaves r)
    (ht : t ∈ r) (y : Y) :
    HasDerivWithinAt (fun a => ω (a, y)) (rate ω (slab r) (t, y)) r t := by
  let f := ω.toContinuousMap (t, y)
  have hcc : SmoothWithin 1 f (slab r) (t, y) := smoothSectionWithin_forms_one_iff.mp (h _ ⟨ht, trivial⟩)
  have hs : SmoothWithin 1 (fun a => f (a, y)) r t :=
    hcc.comp (f := fun a => (a, y)) (smoothWithin_id.prodMk smoothWithin_const) (fun _ hx => ⟨hx, trivial⟩)
  have eq : (fun a => ω (a, y)) = (fun a => f (a, y)) := by
    funext a
    have hm : (a, y) ∈ chartSource (t, y) := by
      rw [chartSource_prod, chartSource_selfModel]
      exact ⟨trivial, mem_of_mem_nhds (chartSource_mem y)⟩
    unfold f Form.toContinuousMap
    rw [tangentBundle_frame_prod hm, tangentBundle_self, tangentBundle_frame_self]
    rfl
  rw [eq]
  have hd := hs.hasFDerivWithinAt_inChart
  rw [leafTargetOn_selfModel, diffWithin_left ht hr (mem_univ y) hcc] at hd
  exact hd.hasDerivWithinAt

abbrev part (ω : Form (ℝ × Y) V n) (t : ℝ) : Form Y V n := pullForm (Prod.mk t) ω

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma part_eq (t : ℝ) (ω : Form (ℝ × Y) V n) (y : Y) :
    part ω t y = Alternating.pull (.inr ℝ ℝ F) (ω (t, y)) := by
  rw [part, pullForm, pullFormWithin_def, diffWithin_inr (mem_univ _) uniqueDiffOnLeaves_univ]

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma part_reg {k : ℕ∞} (h : (forms 1 n).SmoothSectionOn k ω (slab r)) (ht : t ∈ r) :
    (forms 1 n).SmoothSection k (part ω t) :=
  fun y => (h _ ⟨ht, trivial⟩).pullFormWithin (mem_univ y) uniqueDiffOnLeaves_univ (smoothWithin_const.prodMk smoothWithin_id)
    (fun _ _ => ⟨ht, trivial⟩)

variable [CompleteSpace V] [Boundaryless Y] [CompactSpace Y] {p : Orientation Y}

private lemma int_part_exteriorDerivative (hy : Module.finrank ℝ F = n + 1) (hp : p.Regular)
    (h : (forms 1 n).SmoothSectionOn 1 ω (slab r)) (ht : t ∈ r) :
    p.integralForm univ (part (exteriorDerivativeWithin ω (slab r)) t) = 0 := by
  have hc : CompactForm univ univ (part ω t) :=
    ⟨fun y _ => part_reg h ht y, isCompact_univ, subset_rfl,
      fun _ hy hn => False.elim (hn hy)⟩
  have eq : exteriorDerivative (part ω t) = part (exteriorDerivativeWithin ω (slab r)) t :=
    funext fun y => exteriorDerivativeWithin_pullFormWithin (mem_univ y) uniqueDiffOnLeaves_univ (h _ ⟨ht, trivial⟩)
      (smoothWithin_const.prodMk smoothWithin_id) (fun _ _ => ⟨ht, trivial⟩)
  rw [← eq]
  exact hc.stokes_zero hy hp uniqueDiffOnLeaves_univ MeasurableSet.univ
    (fun y _ => ⟨Boundaryless.inside y, univ_mem⟩)

lemma int_part_rate (hy : Module.finrank ℝ F = n) (hp : p.Regular)
    (hs : UniqueDiffOnLeaves (slab (Y := Y) r)) (h : (forms 1 n).SmoothSectionOn 1 ω (slab r)) (ht : t ∈ r) :
    p.integralForm univ (part (rate ω (slab r)) t) =
      p.integralForm univ (part (contract (exteriorDerivativeWithin ω (slab r))) t) := by
  cases n with
  | zero =>
    rw [show rate ω (slab r) = contract (exteriorDerivativeWithin ω (slab r)) from
      funext fun z => (Alternating.contract_alternatingUncurry_zero _ _).symm]
  | succ n =>
    have eq : part (rate ω (slab r)) t =
        part (contract (exteriorDerivativeWithin ω (slab r))) t + part (exteriorDerivativeWithin (contract ω) (slab r)) t := by
      funext y
      rw [Pi.add_apply, part_eq, part_eq, part_eq, cartan h hs ⟨ht, trivial⟩, Alternating.pull_add]
    rw [eq, Orientation.integralForm_add, int_part_exteriorDerivative hy hp (contract_reg h) ht, add_zero]
    · exact hp.integrableForm_of_compactSpace hy (part_reg (contract_reg (exteriorDerivative_reg h hs)) ht)
    · exact hp.integrableForm_of_compactSpace hy (part_reg (exteriorDerivative_reg (contract_reg h) hs) ht)

end Yamabe.Manifolds.Stokes

end

end

end OAI
