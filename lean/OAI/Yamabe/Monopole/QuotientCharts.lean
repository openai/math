module
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothHom
public import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
# Descending coordinates to a covering group

At each point of the quotient use ambient coordinates centred on the identity
of the covering group. Compatibility with the covering map follows directly
from smoothness of left translations.
-/

noncomputable section

namespace Yamabe.Monopole.FiniteQuotient
open Yamabe.Manifolds Yamabe.Manifolds.Space Filter Topology

variable {G Q : Type} [Group G] [TopologicalSpace G] [Space G]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

variable {q : G →* Q} (h : IsLocalHomeomorph q)

omit [Space G] [IsTopologicalGroup Q] in
lemma unit_source : (1:Q) ∈ (h.localInverseAt 1).source := by
  simpa using (h.apply_self_mem_localInverseAt_source (x := 1))

omit [Space G] [IsTopologicalGroup Q] in
lemma unit_inverse : h.localInverseAt 1 1 = (1:G) := by
  simpa using (h.localInverseAt_apply_self (x := 1))

@[implicit_reducible]
public def space : Space Q where
  ambient := ambient G
  embedding x y := embedding (1:G) (h.localInverseAt 1 (x⁻¹*y))
  continuousAt_embedding x := by
    have et : x⁻¹*x ∈ (h.localInverseAt 1).source := by
      rw [inv_mul_cancel]; exact unit_source h
    have c : ContinuousAt (embedding (1:G)) (h.localInverseAt 1 (x⁻¹*x)) := by
      rw [inv_mul_cancel, unit_inverse]
      exact continuousAt_embedding _
    exact (c.comp ((h.localInverseAt 1).continuousAt et)).comp
      (continuousAt_const.mul continuousAt_id)
  parameters := parameters G
  parameter _ := parameter (1:G)
  continuous_parameter := continuous_const

public theorem plain : letI := space h; Unparameterized Q := by
  let := space h
  exact ⟨fun _ _ => rfl⟩

variable [IsTopologicalGroup G]

lemma chart (x : G) :
    letI := space h
    ∀ᶠ y in 𝓝 x, embedding (q x) (q y) = embedding (1:G) (x⁻¹*y) := by
  let := space h
  have ht : x⁻¹*x ∈ (h.localInverseAt 1).target := by
    rw [inv_mul_cancel]; exact h.self_mem_localInverseAt_target
  filter_upwards [(continuousAt_const.mul continuousAt_id).eventually
    ((h.localInverseAt 1).open_target.eventually_mem ht)] with y hy
  change embedding (1:G) (h.localInverseAt 1 ((q x)⁻¹*q y)) = _
  change x⁻¹*y ∈ _ at hy
  have e := (h.localInverseAt 1).right_inv hy
  rw [h.localInverseAt_symm] at e
  rw [← map_inv, ← map_mul, e]

section
variable {X Y : Type} [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
    [Unparameterized Y] {f : X → Y} {x : X}
lemma fits_iff :
    Fits ⊤ f Set.univ x ↔
      ContinuousAt f x ∧ ∀ k : ℕ, ∃ g : parameters X → ambient X → ambient Y,
        Parametric k g (parameter x) (embedding x x) ∧
        ∀ᶠ y in 𝓝 x, g (parameter y) (embedding x y) = embedding (f x) (f y) := by
  constructor
  · intro h
    exact ⟨h.continuous.continuousAt Filter.univ_mem, fun k => by simpa using h.chart k le_top⟩
  · rintro ⟨c,h⟩
    exact ⟨c.continuousWithinAt, ⟨fun _ => parameter (f x), .of_forall fun _ =>
      continuousAt_const, .of_forall fun _ => Unparameterized.leaf ..⟩,
      fun k _ => by simpa using h k⟩

omit [Unparameterized Y] in
lemma sa_iff : SmoothAt ⊤ f x ↔ ∀ᶠ y in 𝓝 x, Fits ⊤ f Set.univ y :=
  ⟨fun h => by simpa using h.test, fun h => ⟨by simpa⟩⟩
end

variable [Unparameterized G] (sm : ∀ a : G, Smooth ⊤ (a * ·))
include sm

public theorem smooth_proj : letI := space h; Smooth ⊤ q := by
  let := space h
  have := plain h
  intro x
  refine sa_iff.mpr (.of_forall (fun y => fits_iff.mpr
    ⟨h.continuous.continuousAt, fun k => ?_⟩))
  obtain ⟨g, pc, hg⟩ := (fits_iff.mp (sa_iff.mp (sm (y⁻¹) y)).self_of_nhds).2 k
  refine ⟨g, pc, ?_⟩
  filter_upwards [hg, chart h y] with z hz ez
  rw [ez]
  simpa using! hz

lemma fits_inverse {s : Q → G} {x : Q} (cs : ContinuousAt s x)
    (es : ∀ᶠ y in 𝓝 x, q (s y) = y) :
    letI := space h; Fits ⊤ s Set.univ x := by
  let := space h
  have := plain h
  refine fits_iff.mpr ⟨cs, fun k => ?_⟩
  obtain ⟨g, pc, hg⟩ := (fits_iff.mp (sa_iff.mp (sm (s x) 1)).self_of_nhds).2 k
  have ec : ∀ᶠ y in 𝓝 x, embedding x y = embedding (1:G) ((s x)⁻¹ * s y) := by
    filter_upwards [cs.eventually (chart h (s x)), es] with y ey sy
    rwa [es.self_of_nhds, sy] at ey
  refine ⟨g, ?_, ?_⟩
  · rw [ec.self_of_nhds, inv_mul_cancel]; exact pc
  · have c : Tendsto (fun y => (s x)⁻¹ * s y) (𝓝 x) (𝓝 (1:G)) := by
      rw [← inv_mul_cancel (s x)]
      exact continuousAt_const.mul cs
    filter_upwards [ec, c.eventually hg] with y ey gy
    rw [ey]
    change g (parameter (1:G)) _ = _
    have e : parameter (1:G) = parameter ((s x)⁻¹ * s y) := Unparameterized.leaf ..
    rw [e]
    simpa using gy

public theorem sa_localInverseAt (x : G) :
    letI := space h; SmoothAt ⊤ (h.localInverseAt x) (q x) := by
  let := space h
  let e := h.localInverseAt x
  refine sa_iff.mpr ?_
  filter_upwards [e.open_source.eventually_mem h.apply_self_mem_localInverseAt_source]
    with y hy
  exact fits_inverse h sm (e.continuousAt hy)
    ((e.open_source.eventually_mem hy).mono fun _ hz => h.apply_localInverseAt_of_mem hz)

end Yamabe.Monopole.FiniteQuotient

namespace Yamabe.Monopole
open Yamabe.Manifolds Filter Topology Function

variable {A B C D : Type*} [TopologicalSpace A] [Space A] [TopologicalSpace B] [Space B]
    [TopologicalSpace C] [Space C] [TopologicalSpace D] [Space D]

/-- A surjective local diffeomorphism. -/
public structure SmoothCover (q : A → B) : Prop where
  smooth : Smooth ⊤ q
  surjective : Surjective q
  inverse (x : A) : ∃ g : B → A, SmoothAt ⊤ g (q x) ∧
    (∀ᶠ y in 𝓝 x, g (q y) = y) ∧ (∀ᶠ y in 𝓝 (q x), q (g y) = y)

namespace SmoothCover

public theorem refl (A : Type*) [TopologicalSpace A] [Space A] : SmoothCover (fun x : A => x) :=
  ⟨smooth_id, surjective_id, fun _ => ⟨id, smoothAt_id, .of_forall (fun _ => rfl), .of_forall (fun _ => rfl)⟩⟩

public theorem prodMap {q : A → B} {p : C → D} (h : SmoothCover q) (k : SmoothCover p) :
    SmoothCover (fun x : A × C => (q x.1, p x.2)) := by
  refine ⟨(h.smooth.comp smooth_fst).prodMk (k.smooth.comp smooth_snd), ?_, fun x => ?_⟩
  · rintro ⟨a,b⟩
    obtain ⟨_,rfl⟩ := h.surjective a
    obtain ⟨_,rfl⟩ := k.surjective b
    exact ⟨(_,_),rfl⟩
  obtain ⟨f,af,lf,rf⟩ := h.inverse x.1
  obtain ⟨g,ag,lg,rg⟩ := k.inverse x.2
  refine ⟨fun y => (f y.1,g y.2),
    (af.comp_of_eq (smoothAt_fst (p := (q x.1,p x.2))) rfl).prodMk
      (ag.comp_of_eq (smoothAt_snd (p := (q x.1,p x.2))) rfl), ?_, ?_⟩
  · filter_upwards [continuousAt_fst.eventually lf, continuousAt_snd.eventually lg]
      with _ a b using Prod.ext a b
  · filter_upwards [continuousAt_fst.eventually rf, continuousAt_snd.eventually rg]
      with _ a b using Prod.ext a b

public theorem comp {p : A → B} {q : B → C} (h : SmoothCover q) (k : SmoothCover p) :
    SmoothCover (fun x => q (p x)) := by
  refine ⟨h.smooth.comp k.smooth, h.surjective.comp k.surjective, fun x => ?_⟩
  obtain ⟨f,af,lf,rf⟩ := k.inverse x
  obtain ⟨g,ag,lg,rg⟩ := h.inverse (p x)
  rw [← lg.self_of_nhds] at af rf
  refine ⟨fun y => f (g y), af.comp ag, ?_, ?_⟩
  · filter_upwards [(k.smooth x).continuousAt.eventually lg, lf] with y gy fy
    rw [gy, fy]
  · filter_upwards [ag.continuousAt.eventually rf, rg] with y fy gy
    rw [fy, gy]

variable {q : A → B} (h : SmoothCover q) {n : ℕ∞}
include h

public theorem descend {f : B → C} (hf : Smooth n (fun x => f (q x))) : Smooth n f := by
  intro y
  obtain ⟨x,rfl⟩ := h.surjective y
  obtain ⟨g,ag,-,rg⟩ := h.inverse x
  refine ((hf _).comp (ag.of_le le_top)).congr_of_eventuallyEq ?_
  exact rg.mono fun _ e => congrArg f e.symm

public theorem sw {f : C → A} {s : Set C} {x : C} (cf : ContinuousWithinAt f s x)
    (hf : SmoothWithin n (fun y => q (f y)) s x) : SmoothWithin n f s x := by
  obtain ⟨g,ag,lg,-⟩ := h.inverse (f x)
  refine ((ag.of_le le_top).comp_smoothWithin_of_eq hf rfl).congr_of_eventuallyEq ?_ lg.self_of_nhds.symm
  exact (cf.eventually lg).mono fun _ e => e.symm

end SmoothCover

variable {G Q : Type} [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
    [Group Q] [TopologicalSpace Q]

public theorem SmoothCover.smoothGroup [Space Q] {q : G →* Q} (h : SmoothCover q) :
    SmoothGroup Q where
  smooth_mul := (h.prodMap h).descend (by
    simpa only [Function.comp_def, map_mul] using h.smooth.comp (show Smooth ⊤ (fun x : G × G => x.1*x.2) from
      SmoothGroup.smooth_mul))
  smooth_inv := h.descend (by
    simpa only [Function.comp_def, map_inv] using h.smooth.comp (show Smooth ⊤ (fun x : G => x⁻¹) from
      SmoothGroup.smooth_inv))

namespace FiniteQuotient

public theorem smoothCover [Unparameterized G] [IsTopologicalGroup Q] {q : G →* Q}
    (h : IsLocalHomeomorph q) (hq : Surjective q) :
    letI := space h; SmoothCover q := by
  let := space h
  have : IsTopologicalGroup G := { continuous_mul := SmoothGroup.smooth_mul.continuous, continuous_inv := SmoothGroup.smooth_inv.continuous }
  have trans (x : G) : Smooth ⊤ (x*·) := SmoothGroup.smooth_mul.comp (smooth_const.prodMk smooth_id)
  refine ⟨smooth_proj h trans, hq, fun x => ?_⟩
  refine ⟨_, sa_localInverseAt h trans x, ?_, ?_⟩
  · filter_upwards [(h.localInverseAt x).open_target.eventually_mem h.self_mem_localInverseAt_target]
      with y hy
    simpa only [h.localInverseAt_symm] using (h.localInverseAt x).right_inv hy
  · filter_upwards [(h.localInverseAt x).open_source.eventually_mem
        h.apply_self_mem_localInverseAt_source] with y hy
    exact h.apply_localInverseAt_of_mem hy

end FiniteQuotient

end Yamabe.Monopole

end

end OAI
