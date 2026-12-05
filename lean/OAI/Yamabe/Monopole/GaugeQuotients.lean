module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import OAI.Yamabe.Monopole.GaugeCoveringGroup
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.Covering.Quotient

namespace OAI

/-!
# Metric on a quotient by a finite normal subgroup
-/

noncomputable section
namespace Yamabe.Monopole.FiniteQuotient

open Function

variable {G : Type} [Group G] [MetricSpace G]

/-- Metric quotient property. -/
public structure IsMetricQuotient {Q : Type} [MetricSpace Q] (q : G → Q) : Prop where
  dist_le (a b : G) : dist (q a) (q b) ≤ dist a b
  exists_min (a : G) (B : Q) : ∃ b, q b = B ∧ dist (q a) B = dist a b

section
variable {Q : Type} [Group Q] [MetricSpace Q]
variable {q : G →* Q} (h : IsMetricQuotient q)
include h

public theorem IsMetricQuotient.surjective : Surjective q := by
  intro x
  obtain ⟨a, rfl, -⟩ := h.exists_min 1 x
  exact ⟨_,rfl⟩

public theorem IsMetricQuotient.left [IsIsometricSMul G G] : IsIsometricSMul Q Q := by
  have le (x y z : Q) : dist (x*y) (x*z) ≤ dist y z := by
    obtain ⟨a, rfl⟩ := h.surjective x
    obtain ⟨b, rfl⟩ := h.surjective y
    obtain ⟨c, rfl, e⟩ := h.exists_min b z
    rw [e, ← map_mul, ← map_mul]
    exact (h.dist_le ..).trans_eq (dist_mul_left ..)
  refine ⟨fun x => Isometry.of_dist_eq fun y z => le_antisymm (le ..) ?_⟩
  simpa only [inv_mul_cancel_left] using! le x⁻¹ (x*y) (x*z)

public theorem IsMetricQuotient.right [IsIsometricSMul Gᵐᵒᵖ G] : IsIsometricSMul Qᵐᵒᵖ Q := by
  have le (x y z : Q) : dist (y*x) (z*x) ≤ dist y z := by
    obtain ⟨a, rfl⟩ := h.surjective x
    obtain ⟨b, rfl⟩ := h.surjective y
    obtain ⟨c, rfl, e⟩ := h.exists_min b z
    rw [e, ← map_mul, ← map_mul]
    exact (h.dist_le ..).trans_eq (dist_mul_right ..)
  refine ⟨fun x => Isometry.of_dist_eq fun y z => le_antisymm (le x.unop y z) ?_⟩
  simpa only [mul_inv_cancel_right] using! le x.unop⁻¹ (y*x.unop) (z*x.unop)
end

variable (K : Subgroup G) [K.Normal] [Finite K]
local notation "q" => QuotientGroup.mk' K

public theorem cover [IsTopologicalGroup G] : IsCoveringMap q :=
 (K.isQuotientCoveringMap (Set.toFinite _).isDiscrete).isCoveringMap

theorem min_length (x : G ⧸ K) : ∃ a, q a = x ∧ ∀ b, q b = x → dist 1 a ≤ dist 1 b := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
  obtain ⟨k,hk⟩ := Finite.exists_min (fun k : K => dist 1 (g*k.val))
  refine ⟨g*k.val, ?_, ?_⟩
  · rw [map_mul, show q k.val = 1 from (QuotientGroup.eq_one_iff _).mpr k.property, mul_one]
  intro b hb
  simpa using hk ⟨g⁻¹*b, QuotientGroup.eq.mp hb.symm⟩

def d (x y : G ⧸ K) := dist (1:G) (min_length K (x⁻¹*y)).choose

variable [IsIsometricSMul G G]

theorem d_min (a : G) (y : G ⧸ K) : ∃ b, q b = y ∧ d K (q a) y = dist a b := by
  let h := min_length K ((q a)⁻¹*y)
  refine ⟨a*h.choose, ?_, ?_⟩
  · rw [map_mul, h.choose_spec.1, mul_inv_cancel_left]
  show dist 1 h.choose = _
  simpa using (dist_mul_left a 1 h.choose).symm

theorem d_le (a b : G) : d K (q a) (q b) ≤ dist a b := by
  apply le_trans ((min_length K _).choose_spec.2 (a⁻¹*b) (by rw [map_mul,map_inv]))
  exact le_of_eq (by simpa using (dist_mul_left a 1 (a⁻¹*b)).symm)

@[implicit_reducible] public def metricRaw : MetricSpace (G ⧸ K) := MetricSpace.ofDistTopology (d K)
  (by
    rintro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K x
    exact le_antisymm ((d_le K a a).trans_eq (dist_self _)) dist_nonneg)
  (by
    suffices h : ∀ x y, d K y x ≤ d K x y from fun x y => le_antisymm (h ..) (h ..)
    intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K x
    obtain ⟨b, rfl, e⟩ := d_min K a y
    rw [e, dist_comm]
    exact d_le ..)
  (by
    intro x y z
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K x
    obtain ⟨b, rfl, e⟩ := d_min K a y
    obtain ⟨c, rfl, f⟩ := d_min K b z
    rw [e,f]
    exact (d_le ..).trans (dist_triangle ..))
  (by
    intro s
    rw [(QuotientGroup.isQuotientMap_mk K).isOpen_preimage.symm, Metric.isOpen_iff]
    constructor
    · intro h x sx
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K x
      obtain ⟨r, rp, hr⟩ := h (x:=a) sx
      refine ⟨r, rp, fun y hy => ?_⟩
      obtain ⟨b, rfl, e⟩ := d_min K a y
      exact hr (Metric.mem_ball_comm.mpr (show dist a b < r from e ▸ hy))

    intro h a ha
    obtain ⟨r, rp, hr⟩ := h (q a) ha
    exact ⟨r,rp, fun b hb => hr (q b) ((d_le ..).trans_lt (Metric.mem_ball_comm.mp hb))⟩)
  (by
    intro x y h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K x
    obtain ⟨b, rfl, e⟩ := d_min K a y
    exact congrArg q (dist_eq_zero.mp (e ▸ h)))

public theorem metricRaw_top :
    (inferInstance : TopologicalSpace (G ⧸ K)) = (metricRaw K).toUniformSpace.toTopologicalSpace :=
  by rfl

@[expose, reducible] public def metric : MetricSpace (G ⧸ K) :=
  (metricRaw K).replaceTopology (metricRaw_top K)

public theorem metric_spec : letI := metric K; IsMetricQuotient q :=
  by let := metric K; exact ⟨d_le K, d_min K⟩

end Yamabe.Monopole.FiniteQuotient

public section

namespace Yamabe.Monopole.FiniteQuotient

variable {G : Type} [Group G]

structure IsSign (a : G) : Prop where
  sq : a * a = 1
  commute : ∀ b, a * b = b * a

namespace IsSign

variable {a b : G} (ha : IsSign a) (hb : IsSign b)

theorem inv_eq (ha : IsSign a) : a⁻¹ = a := (mul_eq_one_iff_inv_eq.mp ha.sq)

include ha in
def sub : Subgroup G where
  carrier := {x | x = 1 ∨ x = a}
  one_mem' := .inl rfl
  mul_mem' := by rintro x y (rfl|rfl) (rfl|rfl) <;> simp [ha.sq]
  inv_mem' := by rintro x (rfl|rfl) <;> simp [ha.inv_eq]

theorem mem_sub (x : G) : x ∈ ha.sub ↔ x = 1 ∨ x = a := by rfl

instance : ha.sub.Normal := by
  refine ⟨?_⟩
  rintro x hx y
  rcases (ha.mem_sub _).mp hx with rfl | rfl
  · simp
  rw [← ha.commute, mul_inv_cancel_right]
  exact hx

instance : Finite ha.sub := by
  exact (Set.finite_singleton a |>.insert 1).to_subtype

def pair : Subgroup G := ha.sub ⊔ hb.sub

theorem mem_pair (x : G) :
    x ∈ ha.pair hb ↔ x = 1 ∨ x = a ∨ x = b ∨ x = a*b := by
  rw [pair, Subgroup.mem_sup_of_normal_right]
  simp only [mem_sub, or_and_right, exists_or, exists_eq_left, one_mul, mul_one]
  tauto

instance : (ha.pair hb).Normal := by unfold pair; infer_instance

instance : Finite (ha.pair hb) := by
  have : (ha.pair hb : Set G) = {1,a,b,a*b} := Set.ext (ha.mem_pair hb)
  suffices h : (ha.pair hb : Set G).Finite from h.to_subtype
  rw [this]
  simp

end IsSign

end Yamabe.Monopole.FiniteQuotient

/-!
# The effective and combined groups
-/
namespace Yamabe.Monopole
open Function FiniteQuotient

namespace GaugeGroup

@[expose] def k1 : CoveringGaugeGroup := .mk (fun i => if i = 1 then 1 else -1) (-1)
@[expose] def k2 : CoveringGaugeGroup := .mk (fun i => if i = 0 then 1 else -1) 1
@[expose] def zLift : CoveringGaugeGroup := .mk (fun _ => -1) 1

theorem sign_mk {g : Fin 3 → Sp1} {c : Circle} (hg : ∀ i, g i = 1 ∨ g i = -1)
    (hc : c = 1 ∨ c = -1) : IsSign (CoveringGaugeGroup.mk g c) := by
  constructor
  · apply CoveringGaugeGroup.ext
    · intro i; rcases hg i with h|h <;> simp [h]
    · rcases hc with h|h <;> simp [h]
  · intro x; apply CoveringGaugeGroup.ext
    · intro i; rcases hg i with h|h <;> simp [h]
    · simp [mul_comm]

theorem sign_k1 : IsSign k1 := sign_mk (by intro i; split <;> simp) (.inr rfl)
theorem sign_k2 : IsSign k2 := sign_mk (by intro i; split <;> simp) (.inl rfl)
theorem sign_zLift : IsSign zLift := sign_mk (fun _ => .inr rfl) (.inl rfl)

end GaugeGroup

private abbrev GaugeKernel : Subgroup CoveringGaugeGroup := GaugeGroup.sign_k1.pair GaugeGroup.sign_k2

def GaugeGroup : Type := CoveringGaugeGroup ⧸ GaugeKernel

namespace GaugeGroup

local notation "K" => GaugeKernel

@[no_expose] instance : Group GaugeGroup := (inferInstance : Group (CoveringGaugeGroup ⧸ K))
@[no_expose] instance : MetricSpace GaugeGroup := metric K
instance : IsTopologicalGroup GaugeGroup :=
    (inferInstance : IsTopologicalGroup (CoveringGaugeGroup ⧸ K))
instance : CompactSpace GaugeGroup := (inferInstance : CompactSpace (CoveringGaugeGroup ⧸ K))

def proj0 : CoveringGaugeGroup →* GaugeGroup := QuotientGroup.mk' K

theorem proj0_eq_one (x : CoveringGaugeGroup) :
    proj0 x = 1 ↔ x = 1 ∨ x = k1 ∨ x = k2 ∨ x = k1*k2 :=
  (QuotientGroup.eq_one_iff _).trans (IsSign.mem_pair ..)

theorem metric_proj0 : IsMetricQuotient proj0 := metric_spec K

instance : IsIsometricSMul GaugeGroup GaugeGroup := metric_proj0.left
instance : IsIsometricSMul GaugeGroupᵐᵒᵖ GaugeGroup := metric_proj0.right

theorem proj0_cover : IsCoveringMap proj0 := cover K
theorem proj0_surjective : Surjective proj0 := metric_proj0.surjective

theorem proj0_ker_finite : Finite proj0.ker :=
  (show proj0.ker = K from QuotientGroup.ker_mk' K) ▸ (inferInstance : Finite K)

@[elab_as_elim]
theorem ind0 {motive : GaugeGroup → Prop} (y : GaugeGroup) (proj : ∀ x, motive (proj0 x)) :
    motive y := proj0_surjective.forall.mpr proj y

section Lift
variable {T : Type*} [Monoid T] (f : CoveringGaugeGroup →* T)
    (h : f k1 = 1) (h' : f k2 = 1)

def lift0 : GaugeGroup →* T := QuotientGroup.lift K f fun x hx => by
  rw [MonoidHom.mem_ker]
  rcases (proj0_eq_one x).mp ((QuotientGroup.eq_one_iff _).mpr hx) with rfl|rfl|rfl|rfl <;>
    simp [h, h']

@[simp] theorem lift0_proj0 (x : CoveringGaugeGroup) : lift0 f h h' (proj0 x) = f x := by rfl

end Lift

@[simp] theorem proj0_k1 : proj0 k1 = 1 := (proj0_eq_one _).mpr (.inr (.inl rfl))
@[simp] theorem proj0_k2 : proj0 k2 = 1 := (proj0_eq_one _).mpr (.inr (.inr (.inl rfl)))

def z : GaugeGroup := proj0 zLift

@[simp] theorem proj0_zLift : proj0 zLift = z := by rfl

theorem sign_z : IsSign z := by
  constructor
  · simp [-proj0_zLift, z, ← map_mul, sign_zLift.sq]
  · intro x; induction x using ind0 with | proj x =>
      simp [-proj0_zLift, z, ← map_mul, sign_zLift.commute]

theorem minus : (-1 : Sp1) ≠ 1 := fun h => by
  have := congrArg Sp1.a h
  norm_num at this

@[simp] theorem z_ne_one : z ≠ 1 := by
  intro hz
  let e (i : Fin 3) (a : CoveringGaugeGroup) (ha : zLift = a) := congrArg (CoveringGaugeGroup.pr i) ha
  rcases (proj0_eq_one zLift).mp hz with h|h|h|h
  · exact minus (by simpa [zLift] using e 0 _ h)
  · exact minus (by simpa [zLift, k1] using e 1 _ h)
  · exact minus (by simpa [zLift, k2] using e 0 _ h)
  · exact minus (by simpa [zLift, k1, k2] using e 2 _ h)

theorem commute_z (x : GaugeGroup) : Commute x z := (sign_z.commute _).symm

@[simp] theorem z_mul_z : z * z = 1 := sign_z.sq
@[simp] theorem inv_z : z⁻¹ = z := sign_z.inv_eq

end GaugeGroup

private abbrev AdjointGaugeKernel : Subgroup GaugeGroup := GaugeGroup.sign_z.sub

def AdjointGaugeGroup : Type := GaugeGroup ⧸ AdjointGaugeKernel

namespace AdjointGaugeGroup

local notation "K" => AdjointGaugeKernel

@[no_expose] instance : Group AdjointGaugeGroup := (inferInstance : Group (GaugeGroup ⧸ K))
@[no_expose] instance : MetricSpace AdjointGaugeGroup := metric K
instance : IsTopologicalGroup AdjointGaugeGroup :=
    (inferInstance : IsTopologicalGroup (GaugeGroup ⧸ K))
instance : CompactSpace AdjointGaugeGroup := (inferInstance : CompactSpace (GaugeGroup ⧸ K))

def proj0 : GaugeGroup →* AdjointGaugeGroup := QuotientGroup.mk' K

theorem proj0_eq_one (x : GaugeGroup) :
    proj0 x = 1 ↔ x = 1 ∨ x = GaugeGroup.z :=
  (QuotientGroup.eq_one_iff _).trans (IsSign.mem_sub ..)

theorem metric_proj0 : IsMetricQuotient proj0 := metric_spec K

instance : IsIsometricSMul AdjointGaugeGroup AdjointGaugeGroup := metric_proj0.left
instance : IsIsometricSMul AdjointGaugeGroupᵐᵒᵖ AdjointGaugeGroup := metric_proj0.right

theorem proj0_cover : IsCoveringMap proj0 := cover K
theorem proj0_surjective : Surjective proj0 := metric_proj0.surjective

theorem proj0_ker_finite : Finite proj0.ker :=
  (show proj0.ker = K from QuotientGroup.ker_mk' K) ▸ (inferInstance : Finite K)

@[elab_as_elim]
theorem ind0 {motive : AdjointGaugeGroup → Prop} (y : AdjointGaugeGroup)
    (proj : ∀ x, motive (proj0 x)) :
    motive y := proj0_surjective.forall.mpr proj y

section Lift
variable {T : Type*} [Monoid T] (f : GaugeGroup →* T)
    (h : f GaugeGroup.z = 1)

def lift0 : AdjointGaugeGroup →* T := QuotientGroup.lift K f fun x hx => by
  rw [MonoidHom.mem_ker]
  rcases (proj0_eq_one x).mp ((QuotientGroup.eq_one_iff _).mpr hx) with rfl|rfl <;>
    simp [h]

@[simp] theorem lift0_proj0 (x : GaugeGroup) : lift0 f h (proj0 x) = f x := by rfl

end Lift

end AdjointGaugeGroup

local notation "HasNullFrameLoop" => Sp1 × Sp1

theorem SpinGaugeGroup.minus : (-1 : HasNullFrameLoop) ≠ 1 := fun h => GaugeGroup.minus (congrArg Prod.fst h)

theorem SpinGaugeGroup.sign : IsSign ((-1 : HasNullFrameLoop), GaugeGroup.z) := by
  constructor
  · refine Prod.ext (Prod.ext ?_ ?_) GaugeGroup.z_mul_z <;> simp
  intro x
  refine Prod.ext (Prod.ext ?_ ?_) (GaugeGroup.sign_z.commute _) <;> simp

private abbrev SpinGaugeKernel : Subgroup (HasNullFrameLoop × GaugeGroup) := SpinGaugeGroup.sign.sub

def SpinGaugeGroup : Type := (HasNullFrameLoop × GaugeGroup) ⧸ SpinGaugeKernel

namespace SpinGaugeGroup

local notation "K" => SpinGaugeKernel

@[no_expose] instance : Group SpinGaugeGroup := (inferInstance : Group ((HasNullFrameLoop × GaugeGroup) ⧸ K))
@[no_expose] instance : MetricSpace SpinGaugeGroup := metric K
instance : IsTopologicalGroup SpinGaugeGroup :=
    (inferInstance : IsTopologicalGroup ((HasNullFrameLoop × GaugeGroup) ⧸ K))
instance : CompactSpace SpinGaugeGroup :=
    (inferInstance : CompactSpace ((HasNullFrameLoop × GaugeGroup) ⧸ K))

def proj0 : (HasNullFrameLoop × GaugeGroup) →* SpinGaugeGroup := QuotientGroup.mk' K

theorem proj0_eq_one (x : HasNullFrameLoop × GaugeGroup) :
    proj0 x = 1 ↔ x = 1 ∨ x = (-1, GaugeGroup.z) :=
  (QuotientGroup.eq_one_iff _).trans (IsSign.mem_sub ..)

theorem metric_proj0 : IsMetricQuotient proj0 := metric_spec K

instance : IsIsometricSMul SpinGaugeGroup SpinGaugeGroup := metric_proj0.left
instance : IsIsometricSMul SpinGaugeGroupᵐᵒᵖ SpinGaugeGroup := metric_proj0.right

theorem proj0_cover : IsCoveringMap proj0 := cover K
theorem proj0_surjective : Surjective proj0 := metric_proj0.surjective

theorem proj0_ker_finite : Finite proj0.ker :=
  (show proj0.ker = K from QuotientGroup.ker_mk' K) ▸ (inferInstance : Finite K)

@[elab_as_elim]
theorem ind0 {motive : SpinGaugeGroup → Prop} (y : SpinGaugeGroup) (proj : ∀ x, motive (proj0 x)) :
    motive y := proj0_surjective.forall.mpr proj y

section Lift
variable {T : Type*} [Monoid T] (f : (HasNullFrameLoop × GaugeGroup) →* T)
    (h : f (-1, GaugeGroup.z) = 1)

def lift0 : SpinGaugeGroup →* T := QuotientGroup.lift K f fun x hx => by
  rw [MonoidHom.mem_ker]
  rcases (proj0_eq_one x).mp ((QuotientGroup.eq_one_iff _).mpr hx) with rfl|rfl <;>
    simp [h]

@[simp] theorem lift0_proj0 (x : HasNullFrameLoop × GaugeGroup) : lift0 f h (proj0 x) = f x := by rfl

end Lift

end SpinGaugeGroup

instance : MeasurableSpace GaugeGroup := borel _
instance : BorelSpace GaugeGroup := ⟨rfl⟩

instance : MeasurableSpace AdjointGaugeGroup := borel _
instance : BorelSpace AdjointGaugeGroup := ⟨rfl⟩

instance : MeasurableSpace SpinGaugeGroup := borel _
instance : BorelSpace SpinGaugeGroup := ⟨rfl⟩

end Yamabe.Monopole

end

end

end OAI
