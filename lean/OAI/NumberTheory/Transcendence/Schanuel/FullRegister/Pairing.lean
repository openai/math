module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Convexity
public import OAI.Analysis.NegligibleDistance
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Basic

/-!
# Pairing the plate and the pad

A sequence of micro-pad states pairs to a macro plate state if the
scaled distance to embedded representatives tends to zero. Thus we can
work across layers without accumulation of errors per metric operation.

Here the notion, distance comparison, and existence for states in band.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Topology

variable {ι α : Type} [Finite α]

/-- The micro pad context at a mantle index. -/
def DigitScale.microstates (M : DigitScale ι) (i : ι) : Microstates :=
  ⟨M.arena i, 0, 1, zero_le_one⟩

/-- Sequence of micro states. -/
abbrev DigitScale.Micro (M : DigitScale ι) (α : Type) [Finite α] :=
  ∀ i : ι, (M.microstates i).Pad α

namespace DigitScale

open CAT
variable (M : DigitScale ι) (i : ι)

/-- `Microstates.embed` specialized to the macro register. Wrapper avoids
transparency issues between `M.width i` and `M.N i + M.N i`. -/
def inset : M.arena i (ComplexDigits (M.width i) α) → (M.microstates i).Ambient α :=
  (M.microstates i).embed

theorem isometry_inset : Isometry (M.inset i (α := α)) := (M.microstates i).isometry_embed

theorem dist_inset (x y : M.arena i (ComplexDigits (M.width i) α)) :
    dist (M.inset i x) (M.inset i y) = dist x y :=
  (M.isometry_inset i).dist_eq ..

theorem wMap_inset : WMap (M.inset i (α := α)) := (M.microstates i).wMap_embed

end DigitScale

namespace FullRegister

variable [StateSpace.Facts] {M : DigitScale ι}

/-- A micro sequence tracks a macro state up to vanishing scaled distance. -/
def Pairs (x : FullRegister M α) (z : M.Micro α) : Prop :=
  M.Negligible fun i => dist (z i).val (M.inset i (x.rep i))

namespace Pairs

variable {x y : FullRegister M α} {z w : M.Micro α}

theorem negligible (hx : Pairs x z) :
    M.Negligible (fun i => dist (z i).val (M.inset i (x.rep i))) := hx

theorem dist_sub (hx : Pairs x z) (hy : Pairs y w) :
    M.Negligible (fun i => dist (z i) (w i) - dist (x.rep i) (y.rep i)) :=
  (hx.negligible.dist_sub_dist hy.negligible).congr (.of_forall fun i => by rw [DigitScale.dist_inset]; rfl)

/-- Transfer a metric approximation of a pair to get another pair. -/
theorem of_negligible (hx : Pairs x z)
    (h : M.Negligible fun i => dist (z i) (w i)) : Pairs x w := by
  change M.Negligible (fun i => dist (z i).val (w i).val) at h
  exact h.symm.trans hx.negligible

theorem congr (hx : Pairs x z) (h : ∀ᶠ i in M.U, z i = w i) : Pairs x w :=
  hx.of_negligible (M.negligible_zero.congr (h.mono fun i hi => by rw [hi, dist_self]))

theorem sq_eq_iff (hx : Pairs x z) (hy : Pairs y w) (c : ℝ) :
    x.sq y = algebraMap ℝ _ c ↔
      M.eval (fun i => dist (z i) (w i) ^ 2) = algebraMap ℝ _ c :=
  ((hx.dist_sub hy).sub_eval_iff c).symm

theorem sq_le_iff (hx : Pairs x z) (hy : Pairs y w) (c : ℝ) :
    x.sq y ≤ algebraMap ℝ _ c ↔
      M.eval (fun i => dist (z i) (w i) ^ 2) ≤ algebraMap ℝ _ c :=
  ((hx.dist_sub hy).sub_le_iff c).symm

theorem sq_zero_iff (hx : Pairs x z) (hy : Pairs y w) :
    x.sq y = 0 ↔ M.Negligible fun i => dist (z i) (w i) := by
  rw [Scale.Negligible, ← map_zero (algebraMap ℝ _), hx.sq_eq_iff hy]

end Pairs

/-- Test pairing using any sequence close enough to standard representatives. -/
theorem pairs_iff_of_sq {x : FullRegister M α} {z : M.Micro α}
    {a : StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α} (ha : StateFamily.sq x.rep a = 0) :
    Pairs x z ↔ M.Negligible fun i => dist (z i).val (M.inset i (a i)) := by
  have h : M.Negligible fun i => dist (M.inset i (x.rep i)) (M.inset i (a i)) := by
    simp_rw [DigitScale.dist_inset]
    exact ha
  exact ⟨fun hz => hz.negligible.trans h, fun hz => hz.trans h.symm⟩

theorem Pairs.of_sq {x y : FullRegister M α} {z : M.Micro α}
    (hx : Pairs x z) (h : x.sq y = 0) : Pairs y z :=
  (pairs_iff_of_sq h).mp hx

end FullRegister

/-- Seam with the metric descent theorem of the Growth library. -/
class Microstates.RepDistance : Prop where
  close [StateSpace.Facts] {ι α : Type} [Finite α] {M : DigitScale ι} {x : FullRegister M α}
    {a : StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α} (ha : a.Represents x) :
    StateFamily.sq x.rep a = 0

namespace FullRegister

variable [StateSpace.Facts] [Microstates.RepDistance] {M : DigitScale ι} {x : FullRegister M α} {z : M.Micro α}

/-- Pairing is independent of representatives. -/
theorem pairs_iff {a : StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α} (ha : a.Represents x) :
    Pairs x z ↔ M.Negligible fun i => dist (z i).val (M.inset i (a i)) :=
  pairs_iff_of_sq (Microstates.RepDistance.close ha)

theorem Pairs.tracks (hx : Pairs x z)
    {a : StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α} (ha : a.Represents x) :
    M.Negligible fun i => dist (z i).val (M.inset i (a i)) :=
  (pairs_iff ha).mp hx

end FullRegister

namespace Microstates

open CAT

variable (d : Microstates) [StateSpace.Facts] [Ready]

theorem projects_tightSet (x : d.Ambient α) :
    Projects (d.tightSet α) x (project (d.tightSet α) x) :=
  d.geoconvex_tightSet.projects d.isClosed_tightSet.isComplete
    (Set.nonempty_coe_sort.mp (inferInstance : Nonempty (d.Pad α))) x

end Microstates

namespace DigitScale

variable [StateSpace.Facts] [Microstates.Ready] (M : DigitScale ι) (i : ι)

/-- A 1-Lipschitz landing on the pad, obtained
by embedding then projecting. No equivariance is assumed. -/
def land (x : M.arena i (ComplexDigits (M.width i) α)) : (M.microstates i).Pad α :=
  ⟨_, ((M.microstates i).projects_tightSet (M.inset i x)).mem⟩

theorem dist_land_inset (x : M.arena i (ComplexDigits (M.width i) α)) (y : (M.microstates i).Pad α) :
    dist (M.land i x).val (M.inset i x) ≤ dist (M.inset i x) y.val := by
  rw [dist_comm]
  exact ((M.microstates i).projects_tightSet _).dist_le y.2

theorem dist_land (x y : M.arena i (ComplexDigits (M.width i) α)) :
    dist (M.land i x) (M.land i y) ≤ dist x y :=
  (((M.microstates i).projects_tightSet _).contract
    ((M.microstates i).projects_tightSet _)).trans_eq (M.dist_inset i x y)

theorem continuous_land : Continuous (M.land i (α := α)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using M.dist_land i x y)).continuous

end DigitScale

namespace FullRegister

variable [StateSpace.Facts] [Microstates.Ready] [Microstates.RepDistance]
    {M : DigitScale ι} {x : FullRegister M α} {a : StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α}

theorem pairs_land (ha : a.Represents x) (hc : StateFamily.Caps 0 1 a) :
    Pairs x (fun i => M.land i (a i)) := by
  obtain ⟨C, _, cover⟩ := Microstates.Ready.cover
  rw [pairs_iff ha]
  refine (Scale.negligible_const M.weight_tendsto
    (C * (1 - 0) * √(Nat.card α))).bound_dist ?_
  filter_upwards [hc] with i hi
  obtain ⟨y, hy⟩ := cover (M.microstates i) (a i) hi
  exact (M.dist_land_inset i _ y).trans hy

theorem exists_pairs (hb : LimitState.Band 0 1 x) : ∃ z, Pairs x z := by
  obtain ⟨a, ha, hc⟩ := hb.exists_rep
  exact ⟨_, pairs_land ha hc⟩

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel
