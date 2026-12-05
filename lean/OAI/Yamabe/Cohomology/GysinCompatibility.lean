module

public import OAI.Yamabe.Cohomology.LocalGenerators
import OAI.Yamabe.Cohomology.ThomNaturality
import OAI.Yamabe.Cohomology.ClosedExtension
import OAI.Yamabe.Cohomology.LocalDuality

namespace OAI

/-!
# Duality and Gysin compatibility for Alexander–Spanier trace
-/

noncomputable section

public section

/-!
## Poincaré duality from trace

Apply the spread duality criterion to compactly supported cochains,
adjusting their differential by a grading sign to match the signless
duality convention of that criterion.
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X]
variable (D : ℤ)

private def F : cochainComplex X →ₗ[ℚ] cochainComplex X :=
  ((-1:ℚ)^D) • cochainComplex.σ.toLinearMap

private lemma F_eq (a : cochainComplex X) : F D a = (-1:ℚ)^D • cochainComplex.σ a := rfl

private lemma sign_sq : (-1:ℚ)^D * (-1:ℚ)^D = 1 := by
  rw [← mul_zpow]
  simp

private lemma FF (a : cochainComplex X) : F D (F D a) = a := by
  rw [F_eq, F_eq, map_smul, cochainComplex.σ_σ, smul_smul, sign_sq, one_smul]

private lemma dF (a : cochainComplex X) : (cochainComplex X).d (F D a) = -F D
    ((cochainComplex X).d a) := by
  rw [F_eq, F_eq, map_smul, cochainComplex.d_σ, smul_neg]

private lemma Fp (n : ℤ) (a : cochainComplex X) :
    F D ((cochainComplex X).p n a) = (cochainComplex X).p n (F D a) := by
  rw [F_eq, F_eq, map_smul, cochainComplex.σ_p, cochainComplex.p_σ]

variable (X) in
private abbrev twist : RationalComplex where
  carrier := cochainComplex X
  p := (cochainComplex X).p
  d := (cochainComplex X).d.comp (F D)
  project_comp := (cochainComplex X).project_comp
  d_comp_d a := by rw [LinearMap.comp_apply, LinearMap.comp_apply, dF, (cochainComplex X).d_comp_d, map_zero, neg_zero]
  d_project n a := by rw [LinearMap.comp_apply, Fp, (cochainComplex X).d_project]; rfl

private lemma td (a : cochainComplex X) :
    (twist X D).d a = (cochainComplex X).d (F D a) := rfl

private lemma td_zero (a : cochainComplex X) :
    (twist X D).d a = 0 ↔ (cochainComplex X).d a = 0 := by
  have inj : Function.Injective (F D (X := X)) :=
    Function.LeftInverse.injective (FF D)
  rw [td, dF, neg_eq_zero, map_eq_zero_iff _ inj]

variable [MetrizableSpace X]

private lemma F_mem {U : Opens X} {a : cochainComplex X} (ha : a ∈ (Ac.spread X).subspace U) :
    F D a ∈ (Ac.spread X).subspace U := by
  rw [F_eq]
  exact Submodule.smul_mem _ _ ⟨ha.1.σ, (supp_σ _).subset.trans ha.2⟩

private lemma texact (U : Opens X) (a : cochainComplex X) :
    (∃ b ∈ (Ac.spread X).subspace U, (twist X D).d b = a) ↔
      ∃ b ∈ (Ac.spread X).subspace U, (cochainComplex X).d b = a := by
  constructor <;> rintro ⟨b, hb, e⟩
  · exact ⟨_, F_mem D hb, e⟩
  · exact ⟨_, F_mem D hb, by rw [td, FF, e]⟩

variable {D} {t : TraceAtlas D X} (h : t.Oriented)
include h

private lemma trF (a : cochainComplex X) : t.trace (F D a) = t.trace a := by
  rw [← h.tr_spec.homogeneous, ← Fp, F_eq, cochainComplex.σ_p,
    smul_smul, sign_sq, one_smul, h.tr_spec.homogeneous]

private lemma adjoint_d (v : cochainComplex X) (hv : compactSupport v) (a : cochainComplex X) :
    t.trace (a * (cochainComplex X).d (F D v)) = t.trace ((cochainComplex X).d a * v) := by
  have z := h.tr_spec.coboundary (hv.mul_left a)
  rw [cochainComplex.d_mul, map_add] at z
  have e : a * F D ((cochainComplex X).d v) = F D (cochainComplex.σ a * (cochainComplex X).d v) := by
    rw [F_eq, F_eq, map_mul, cochainComplex.σ_σ, mul_smul_comm]
  rw [dF, mul_neg, map_neg, e, trF h, eq_comm, eq_neg_iff_add_eq_zero]
  exact z

private lemma adjoint_p (n : ℤ) (v a : cochainComplex X) :
    t.trace (a * (cochainComplex X).p n v) = t.trace ((cochainComplex X).p (D - n) a * v) := by
  have l := cochainComplex.p_mul_p (D - n) n a v
  have r := cochainComplex.p_p_mul (D - n) n a v
  rw [sub_add_cancel] at l r
  rw [← h.tr_spec.homogeneous, l, ← r, h.tr_spec.homogeneous]

omit h in
private def pair (t : TraceAtlas D X) : cochainComplex X →ₗ[ℚ] cochainComplex X →ₗ[ℚ] ℚ where
  toFun v := {
    toFun := fun a => t.trace (a * v)
    map_add' := by intros; rw [add_mul, map_add]
    map_smul' := by intros; rw [smul_mul_assoc, map_smul]; rfl }
  map_add' u v := LinearMap.ext (fun a => by
    change t.trace (a * (u+v)) = t.trace (a*u) + t.trace (a*v)
    rw [mul_add, map_add])
  map_smul' q v := LinearMap.ext (fun a => by
    change t.trace (a * (q • v)) = q • t.trace (a * v)
    rw [mul_smul_comm, map_smul])

private lemma dual :
    SupportCosheaf.Duality (E := twist X D) (Ac.spread X) D (pair t) where
  graded := {
    d := fun ha => (Ac.graded X).d (F_mem D ha)
    p := (Ac.graded X).p }
  d v hv a := adjoint_d h v hv.1 a
  p n v _ a := adjoint_p h n v a
  locality := by
    intro U v hv a ha
    change cochainComplex.pull (incl U) a = 0 at ha
    change cochainComplex X at v
    have e : a * v = 0 := by
      rw [← push_pull ((supp_mul_right a v).trans hv.2), map_mul, ha, zero_mul, map_zero]
    change t.trace (a * v) = 0
    rw [e, map_zero]
  vanishesAbove U n hn v hv hp hd :=
    (texact D U v).mpr (h.vanishesAbove U n hn hv hp ((td_zero D v).mp hd))
  basis := by
    intro x U hx
    obtain ⟨V, hx, hVU, f⟩ := h.basis x U hx
    obtain ⟨z, hz⟩ := t.exists_localGenerator x
    refine ⟨V, hx, hVU,
      ⟨z, hz.within hx, hz.is, (td_zero D z).mpr hz.closed, ?_⟩, ?_⟩
    · change t.trace (1 * z) ≠ 0
      rw [one_mul, h.tr_spec.normalized hz]
      exact one_ne_zero
    · intro n v hv hp hd he
      change cochainComplex X at v
      change t.trace (1 * v) = 0 at he
      rw [one_mul] at he
      obtain ⟨w, hw, ew⟩ :=
        f.boundary (h.traceOn V) hx hz hv ((td_zero D v).mp hd) he
      exact (texact D U v).mpr ⟨w, (Ac.spread X).mono hVU hw, ew⟩

theorem Oriented.pd {n : ℤ} {a : cochainComplex X} (hn : (cochainComplex X).HasDegree n a)
    (hc : compactSupport a) (hz : (cochainComplex X).d a = 0)
    (hvan : ∀ b : cochainComplex X, (cochainComplex X).HasDegree (D - n) b → (cochainComplex X).d b = 0 → t.trace (b * a) = 0) :
    ∃ c : cochainComplex X, compactSupport c ∧ (cochainComplex X).d c = a := by
  obtain ⟨c, hmem, e⟩ := (texact D ⊤ a).mp ((dual h).primitive n a
    (Ac.mem_spread_top.mpr hc) hn ((td_zero D a).mpr hz) hvan)
  exact ⟨c, hmem.1, e⟩

end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

/-!
## Topological facts from product charts
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas.ProductCharts

open Yamabe.Fredholm Filter Topology TopologicalSpace Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {D D' : ℤ} {t : TraceAtlas D X} {u : TraceAtlas D' Y}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {i : C(X,Y)} {g : C(Y,E)} {o : LinearOrientation E}
  (h : t.ProductCharts u i g o)

include h

lemma dim [Nonempty X] : D' = D + Module.finrank ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨F, gF, mF, hF, p, a, b, ha, hb, -⟩ := h x
  rw [← t.dim ha, ← u.dim hb, Module.finrank_prod, Nat.cast_add]

lemma zero (x : X) : g (i x) = 0 := by
  obtain ⟨F, gF, mF, hF, p, a, b, ha, hb, h1, h2⟩ := h x
  rw [← h2.self_of_nhds, h1.self_of_nhds]

@[expose] def lift : C(X, ↥(g ⁻¹' ({0} : Set E))) where
  toFun x := ⟨i x, h.zero x⟩
  continuous_toFun := i.continuous.subtype_mk _

/-- The inclusion is an open embedding into the zero fiber. -/
lemma lift_open (hi : Function.Injective i) : IsOpenEmbedding h.lift := by
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨h.lift.continuous, fun _ _ e => hi (congrArg Subtype.val e), ?_⟩
  intro W hW
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨F, gF, mF, hF, p, a, b, ha, hb, h1, h2⟩ := h x
  obtain ⟨V, hxV, hV, eb⟩ := (u.chart hb).shrink h2
  obtain ⟨U, hxU, hU, ea⟩ := (t.chart ha).shrink
    (inter_mem (hW.mem_nhds hx) (inter_mem h1 (i.continuous.continuousAt (V.isOpen.mem_nhds hxV))))
  let R := {y : Y | (b y).1 ∈ range ((U : Set X).domRestrict a)}
  have ho : IsOpen ((V : Set Y) ∩ R) :=
    (continuousOn_iff_continuous_domRestrict.mpr eb.continuous).fst.isOpen_inter_preimage
      V.isOpen ea.isOpen_range
  refine mem_of_superset ((ho.preimage continuous_subtype_val).mem_nhds ?_) ?_
  · exact ⟨hxV, ⟨⟨x, hxU⟩, (congrArg Prod.fst h1.self_of_nhds).symm⟩⟩
  · rintro y ⟨hy, z, he⟩
    obtain ⟨hzW, hz, hzV⟩ := hU z.property
    refine ⟨_, hzW, Subtype.ext ?_⟩
    have : b (i z.1) = b y.1 := Eq.trans hz (Prod.ext he (Eq.trans (hV hy) y.property).symm)
    exact congrArg (Subtype.val : V → Y)
      (eb.injective (a₁ := ⟨_, hzV⟩) (a₂ := ⟨_, hy⟩) this)

end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas.ProductCharts

/-!
## Cochains meeting a fiber in a compact subset of a specified slice
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

open Topology TopologicalSpace Set Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
  {D : ℤ} {t : TraceAtlas D X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
  {D' : ℤ} {u : TraceAtlas D' Y}
  (i : C(X,Y)) (g : C(Y,E))

structure GoodLift (b : cochainComplex Y) : Prop where
  disjoint : Disjoint (supp ((cochainComplex Y).d b)) (g ⁻¹' {0})
  compact : IsCompact (supp b ∩ g ⁻¹' {0})
  range : supp b ∩ g ⁻¹' {0} ⊆ Set.range i

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetrizableSpace Y] in
lemma isClosed_meet (b : cochainComplex Y) :
    IsClosed (supp b ∩ g ⁻¹' {0}) :=
  (isClosed_supp _).inter (isClosed_singleton.preimage g.continuous)

namespace GoodLift

omit [MetrizableSpace X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetrizableSpace Y] in
lemma zero : GoodLift i g 0 :=
  ⟨by simp, by simp, by simp⟩

variable {i g} {a b : cochainComplex Y}

omit [MetrizableSpace X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetrizableSpace Y] in
lemma add (ha : GoodLift i g a) (hb : GoodLift i g b) : GoodLift i g (a+b) := by
  have hs : supp (a+b) ∩ g ⁻¹' {0} ⊆ supp a ∩ g ⁻¹' {0} ∪ supp b ∩ g ⁻¹' {0} := by
    rw [← union_inter_distrib_right]
    exact inter_subset_inter (supp_add ..) subset_rfl
  refine ⟨?_, (ha.compact.union hb.compact).of_isClosed_subset (isClosed_meet ..) hs,
    hs.trans (union_subset ha.range hb.range)⟩
  rw [map_add]
  exact (ha.disjoint.union_left hb.disjoint).mono_left (supp_add ..)

omit [MetrizableSpace X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetrizableSpace Y] in
lemma mono_supp (hb : GoodLift i g b)
    (h1 : supp a ⊆ supp b) (h2 : supp ((cochainComplex Y).d a) ⊆ supp ((cochainComplex Y).d b)) :
    GoodLift i g a :=
  ⟨hb.disjoint.mono_left h2,
    hb.compact.of_isClosed_subset (isClosed_meet ..) (inter_subset_inter h1 subset_rfl),
    (inter_subset_inter h1 subset_rfl).trans hb.range⟩

omit [MetrizableSpace X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetrizableSpace Y] in
lemma smul (ha : GoodLift i g a) (q : ℚ) : GoodLift i g (q • a) :=
  ha.mono_supp (supp_smul ..) (by rw [map_smul]; exact supp_smul ..)

omit [MetrizableSpace X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetrizableSpace Y] in
lemma sub (ha : GoodLift i g a) (hb : GoodLift i g b) : GoodLift i g (a-b) := by
  simpa [sub_eq_add_neg] using ha.add (hb.smul (-1))

omit [MetrizableSpace X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetrizableSpace Y] in
lemma p (hb : GoodLift i g b) (n : ℤ) : GoodLift i g ((cochainComplex Y).p n b) :=
  hb.mono_supp (supp_p ..) (by rw [(cochainComplex Y).d_project]; exact supp_p ..)

variable {o : LinearOrientation E}

omit [MetrizableSpace X] [MetrizableSpace Y] in
lemma closed_pull (hb : GoodLift i g b) (h : t.ProductCharts u i g o) :
    (cochainComplex X).d (cochainComplex.pull i b) = 0 := by
  rw [cochainComplex.d_pull, ← supp_eq_empty]
  exact eq_empty_of_forall_notMem fun x hx =>
    Set.disjoint_left.mp hb.disjoint (supp_pull _ _ hx) (h.zero x)

end GoodLift

@[expose] def fiberIncl : C(↥(g ⁻¹' ({0} : Set E)), Y) := ⟨_, continuous_subtype_val⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetrizableSpace Y] in
lemma fiberIncl_closed : IsClosedEmbedding (fiberIncl g) :=
  (isClosed_singleton.preimage g.continuous).isClosedEmbedding_subtypeVal

namespace GoodLift

variable {i g} {b : cochainComplex Y} {o : LinearOrientation E}

omit [MetrizableSpace X] [MetrizableSpace Y] in
lemma fiber_supp (hb : GoodLift i g b) (h : t.ProductCharts u i g o) :
    supp (cochainComplex.pull (fiberIncl g) b) ⊆ Set.range h.lift := by
  intro z hz
  obtain ⟨x, hx⟩ := hb.range (show z.val ∈ _ from ⟨supp_pull _ _ hz, z.property⟩)
  exact ⟨x, Subtype.ext hx⟩

omit [MetrizableSpace X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetrizableSpace Y] in
lemma compactSupport_preimage (hb : GoodLift i g b) :
    IsCompact (fiberIncl g ⁻¹' supp b) := by
  rw [(fiberIncl_closed g).isEmbedding.isInducing.isCompact_iff, image_preimage_eq_inter_range]
  have hr : Set.range (fiberIncl g) = g ⁻¹' {0} := Subtype.range_val
  rw [hr]
  exact hb.compact

omit [MetrizableSpace X] [MetrizableSpace Y] in
lemma compactSupport_pull (hb : GoodLift i g b) (h : t.ProductCharts u i g o)
    (hi : Function.Injective i) :
    compactSupport (cochainComplex.pull i b) := by
  change compactSupport (cochainComplex.pull ((fiberIncl g).comp h.lift) b)
  rw [cochainComplex.pull_comp]
  exact (compactSupport.of_subset hb.compactSupport_preimage (supp_pull ..)).pull_open
    (h.lift_open hi) (hb.fiber_supp h)

end GoodLift

omit [MetrizableSpace Y] in
lemma supp_gysin (o : LinearOrientation E) (b : cochainComplex Y) :
    supp (b * cochainComplex.pull g (thom o 0)) ⊆ supp b ∩ g ⁻¹' {0} :=
  (supp_mul ..).trans (inter_subset_inter subset_rfl
    ((supp_pull ..).trans (preimage_mono (supp_thom ..))))

end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

/-!
## Local representatives for Gysin

In product charts we extend a slice local generator to the ambient space using
the tangent coordinates, cutting off away from where it meets the zero fiber.
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

open Topology TopologicalSpace Set Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
  {D : ℤ} {t : TraceAtlas D X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
  {D' : ℤ} {u : TraceAtlas D' Y}
  {i : C(X,Y)} {g : C(Y,E)} {o : LinearOrientation E}

open Filter

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : LinearOrientation F} {a : X → F} {b : Y → F × E} {x : X} {V : Opens Y}

/-- Data resulting from cutting off the pullback of the tangential Thom
cocycle, on an ambient chart neighborhood. -/
structure LocalLift (i : C(X,Y)) (g : C(Y,E)) (x : X)
    (p : LinearOrientation F) (a : X → F) (b : Y → F × E) (B : cochainComplex Y)
    (V : Opens Y) (c : C(V,F × E)) : Prop where
  mem : i x ∈ V
  embed : IsOpenEmbedding c
  chart : ∀ y, c y = b y.val
  snd : ∀ y, (c y).2 = g y.val
  eq : cochainComplex.pull (incl V) B = cochainComplex.pull ((ContinuousMap.fst).comp c) (thom p (a x))
  supp_at : supp B ∩ g ⁻¹' {0} ⊆ {i x}

omit [MetrizableSpace X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma exists_localLift (p : LinearOrientation F)
    (hb : LocalChart b (i x)) (h0 : b (i x) = (a x, 0))
    (h2 : ∀ᶠ y in 𝓝 (i x), (b y).2 = g y) :
    ∃ B V c, LocalLift i g x p a b B V c := by
  obtain ⟨W, hx, hW, e⟩ := hb.shrink h2
  let c : C(W,F × E) := ⟨_, e.continuous⟩
  let π : C(W,F) := ContinuousMap.fst.comp c
  obtain ⟨V, hVW, B, hxV, hs, he⟩ := extend_near hx (cochainComplex.pull π (thom p (a x)))
  rw [← cochainComplex.pull_comp] at he
  refine ⟨B, V, c.comp (inclTo hVW),
    hxV, e.comp (sub_open _), fun _ => rfl, fun y => hW (hVW y.2), he, ?_⟩
  rintro y ⟨hy, hy0⟩
  obtain ⟨z, hz, rfl⟩ := hs hy
  have hz1 : π z = a x := supp_thom _ _ (supp_pull _ _ hz)
  have hz2 : (b z.1).2 = 0 := Eq.trans (hW z.2) hy0
  have he : b z.1 = b (i x) := by
    rw [h0]
    exact Prod.ext hz1 hz2
  have : z = ⟨i x, hx⟩ := e.injective he
  exact congrArg Subtype.val this

namespace LocalLift

variable {B : cochainComplex Y} {c : C(V,F × E)} (L : LocalLift i g x p a b B V c)
include L

omit [MetrizableSpace X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetrizableSpace Y] in
lemma good : GoodLift i g B := by
  refine ⟨Set.disjoint_left.mpr ?_,
    isCompact_singleton.of_isClosed_subset (isClosed_meet ..) L.supp_at,
    L.supp_at.trans (singleton_subset_iff.mpr ⟨x, rfl⟩)⟩
  intro y hy hy0
  have ey : y = i x := L.supp_at ⟨supp_d _ hy, hy0⟩
  subst y
  have hx : (⟨i x, L.mem⟩ : V) ∈ incl V ⁻¹' supp ((cochainComplex Y).d B) := hy
  rw [← supp_pull_of_open (incl_open V).isOpenMap, ← cochainComplex.d_pull, L.eq,
    cochainComplex.d_pull, d_thom, map_zero, supp_zero] at hx
  exact hx

omit [MetrizableSpace X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetrizableSpace Y] in
lemma localGenerator (hi : Function.Injective i) (h0 : ∀ z, g (i z) = 0)
    (hp : t.positive p a x)
    (h1 : ∀ᶠ z in 𝓝 x, b (i z) = (a z, 0)) :
    t.LocalGenerator x (cochainComplex.pull i B) := by
  obtain ⟨U, hx, hU, e⟩ := (t.chart hp).shrink
    (inter_mem h1 (i.continuous.continuousAt (V.isOpen.mem_nhds L.mem)))
  let j : C(U,V) :=
    ⟨fun z => ⟨i z.1, (hU z.2).2⟩,
      (i.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ca : C(U,F) := ⟨_, e.continuous⟩
  refine ⟨?_, F, _, _, _, p, a, U, ca, hp, hx, fun _ => rfl, e, ?_⟩
  · exact fun z hz => hi (L.supp_at ⟨supp_pull _ _ hz, h0 z⟩)
  have ef : (ContinuousMap.fst.comp c).comp j = ca := by
    apply ContinuousMap.ext
    intro z
    exact congrArg Prod.fst (Eq.trans (L.chart (j z)) (hU z.2).1)
  rw [← cochainComplex.pull_comp, show i.comp (incl U) = (incl V).comp j from rfl,
    cochainComplex.pull_comp, L.eq, ← cochainComplex.pull_comp, ef]

omit [MetrizableSpace X] in
lemma product (hb : u.positive (LinearOrientation.prod p o) b (i x))
    (h0 : b (i x) = (a x, 0))
    (hprod : CohomologousOn {(a x, (0 : E))}
      (thom (LinearOrientation.prod p o) (a x, 0))
      (cochainComplex.pull .fst (thom p (a x)) * cochainComplex.pull .snd (thom o 0))) :
    ∃ d, u.LocalGenerator (i x) d ∧ CohomologousOn {i x} d (B * cochainComplex.pull g (thom o 0)) := by
  obtain ⟨d, hd, ed⟩ := exists_localGenerator_chart hb L.mem L.chart L.embed
  refine ⟨d, hd, exact_point L.mem hd.1 ((supp_gysin ..).trans L.supp_at) ?_⟩
  have eg : g.comp (incl V) = ContinuousMap.snd.comp c :=
    (ContinuousMap.ext L.snd).symm
  rw [ed, h0, map_mul, L.eq, ← cochainComplex.pull_comp, eg, cochainComplex.pull_comp, cochainComplex.pull_comp, ← map_mul]
  apply (hprod.pull c).mono
  intro z hz
  have he : c z = c ⟨i x, L.mem⟩ :=
    Eq.trans hz ((L.chart ⟨i x, L.mem⟩).trans h0).symm
  exact congrArg Subtype.val (L.embed.injective he)

end LocalLift

end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

/-!
## Gysin compatibility

Let `i` identify X with a relatively open subset of the zero fiber Z
of g on Y. Consider B closed near Z with support meeting Z compactly
inside the image of i. Restricting B to X and multiplying B by
the pulled-back Thom cocycle of zero both give compactly supported
cocycles. We show they have equal traces.

First suppose the restriction is a compact coboundary. It is then a
compact coboundary on Z as well. By Alexander–Spanier support extension, B already has
a primitive near Z whose support meets Z compactly. Multiplying by the
Thom cocycle therefore gives a compact coboundary too.

By linearity this reduces the trace comparison to convenient choices
of B giving generators upon restriction. We can use local local generators and
product charts (preceding section).
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

open Topology TopologicalSpace Set Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
  {D : ℤ} {t : TraceAtlas D X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
  {D' : ℤ} {u : TraceAtlas D' Y}
  {i : C(X,Y)} {g : C(Y,E)} {o : LinearOrientation E}

variable (hX : t.Oriented) (hY : u.Oriented)
  (h : t.ProductCharts u i g o) (hi : Function.Injective i)

include h hi in
omit [MetrizableSpace X] in
private theorem gysin_exact {b : cochainComplex Y} (hb : GoodLift i g b)
    {a : cochainComplex X} (ha : compactSupport a) (he : (cochainComplex X).d a = cochainComplex.pull i b) :
    ∃ p : cochainComplex Y, compactSupport p ∧ (cochainComplex Y).d p = b * cochainComplex.pull g (thom o 0) := by
  let a' := cochainComplex.push h.lift a
  have ha' : compactSupport a' := ha.push (h.lift_open hi)
  have e : (cochainComplex _).d a' = cochainComplex.pull (fiberIncl g) b := by
    dsimp only [a']
    rw [cochainComplex.d_push (h.lift_open hi) (ha.closed _), he]
    change cochainComplex.push h.lift (cochainComplex.pull ((fiberIncl g).comp h.lift) b) = _
    rw [cochainComplex.pull_comp, cochainComplex.push_pull (h.lift_open hi) (hb.fiber_supp h)]
  have hd : ∀ z, fiberIncl g z ∉ supp ((cochainComplex Y).d b) :=
    fun z hz => Set.disjoint_left.mp hb.disjoint hz z.property
  obtain ⟨c, -, hec, hs, -⟩ := cochainComplex.extend_d (fiberIncl_closed g) e hd isOpen_univ
    (subset_univ _)
  refine ⟨c * cochainComplex.pull g (thom o 0), ?_, ?_⟩
  · apply compactSupport.of_subset
      ((ha'.isCompact.union hb.compactSupport_preimage).image (fiberIncl g).continuous)
    intro y hy
    obtain ⟨hc, h0⟩ := supp_gysin _ _ _ hy
    exact ⟨⟨y, h0⟩, hs hc, rfl⟩
  · rw [cochainComplex.d_mul, cochainComplex.d_pull, d_thom, map_zero, mul_zero, add_zero]
    apply cochainComplex.mul_congr_left
    intro y hy
    have h0 : y ∈ g ⁻¹' {0} := supp_thom _ _ (supp_pull _ _ hy)
    exact hec ⟨y, h0⟩

/-- A subspace: restrictions, modulo compact coboundaries, of good
lifts for which the desired Gysin equality holds. -/
private def transported (t : TraceAtlas D X) (u : TraceAtlas D' Y)
    (i : C(X,Y)) (g : C(Y,E)) (o : LinearOrientation E) : Submodule ℚ (cochainComplex X) where
  carrier := {a | ∃ b : cochainComplex Y, GoodLift i g b ∧
    u.trace (b * cochainComplex.pull g (thom o 0)) = t.trace a ∧
    ∃ p : cochainComplex X, compactSupport p ∧ (cochainComplex X).d p = a - cochainComplex.pull i b}
  zero_mem' := ⟨0, GoodLift.zero .., by simp, 0, compactSupport.zero, by simp⟩
  add_mem' := by
    rintro a a' ⟨b, hb, ht, p, hp, he⟩ ⟨b', hb', ht', p', hp', he'⟩
    exact ⟨b+b', hb.add hb', by rw [add_mul, map_add, map_add, ht, ht'],
      p+p', hp.add hp', by rw [map_add, he, he', map_add, add_sub_add_comm]⟩
  smul_mem' := by
    rintro q a ⟨b, hb, ht, p, hp, he⟩
    exact ⟨q • b, hb.smul q, by rw [smul_mul_assoc, map_smul, map_smul, ht],
      q • p, hp.smul q, by rw [map_smul, he, smul_sub, map_smul]⟩

include hX hY h hi

private theorem transported_all :
    (Ac.spread X).cycles D ⊤ ≤ transported t u i g o := by
  apply hX.orientation.generate
  · intro x _
    obtain ⟨F, gF, mF, hF, p, a, b, hp, hb, h1, h2⟩ := h x
    obtain ⟨B, V, c, L⟩ := exists_localLift p (u.chart hb) h1.self_of_nhds h2
    have ht := L.localGenerator hi h.zero hp h1
    obtain ⟨d, hd, q, hq, he⟩ := L.product hb h1.self_of_nhds (thom_prod ..)
    refine ⟨_, ht, B, L.good, ?_, 0, compactSupport.zero, by simp⟩
    rw [hX.tr_spec.normalized ht, ← hY.tr_spec.normalized hd]
    symm
    rw [← sub_eq_zero, ← map_sub, ← he]
    exact hY.tr_spec.coboundary (compactSupport.of_subset isCompact_singleton hq)
  · intro p hp
    exact ⟨0, GoodLift.zero .., by rw [zero_mul, map_zero, hX.tr_spec.coboundary hp.1],
      p, hp.1, by simp⟩

private theorem gysin_top {b : cochainComplex Y} (hb : GoodLift i g b)
    (hdeg : (cochainComplex X).HasDegree D (cochainComplex.pull i b)) :
    u.trace (b * cochainComplex.pull g (thom o 0)) = t.trace (cochainComplex.pull i b) := by
  have hc : cochainComplex.pull i b ∈ (Ac.spread X).cycles D ⊤ :=
    ⟨Ac.mem_spread_top.mpr (hb.compactSupport_pull h hi), hdeg, hb.closed_pull h⟩
  obtain ⟨b', hb', ht', p, hp, he⟩ := transported_all hX hY h hi hc
  obtain ⟨q, hq, eq⟩ := gysin_exact h hi (hb.sub hb') hp (he.trans (map_sub ..).symm)
  rw [← ht', ← sub_eq_zero, ← map_sub, ← sub_mul, ← eq]
  exact hY.tr_spec.coboundary hq

theorem Oriented.gysin {b : cochainComplex Y} (hb : GoodLift i g b) :
    u.trace (b * cochainComplex.pull g (thom o 0)) = t.trace (cochainComplex.pull i b) := by
  rcases isEmpty_or_nonempty X with he|hne
  · exact gysin_top hX hY h hi hb (GermEq.ext fun x => isEmptyElim x)
  let c := cochainComplex.pull g (thom o 0)
  have hc : (cochainComplex Y).HasDegree (Module.finrank ℝ E) c := (is_thom ..).A_pull g
  have eq : (cochainComplex Y).p D' (b * c) = (cochainComplex Y).p D b * c := by
    simpa only [h.dim, hc.eq] using (cochainComplex.p_mul_p D (Module.finrank ℝ E) b c)
  rw [← hY.tr_spec.homogeneous, ← hX.tr_spec.homogeneous, eq, cochainComplex.p_pull]
  exact gysin_top hX hY h hi (hb.p D) (((cochainComplex Y).hasDegree_p ..).A_pull _)

end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

end

end

end OAI
