module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
public import OAI.NumberTheory.Langlands.NSAVClosed
public import OAI.NumberTheory.Langlands.BallField

/-!
# Two stages of specialization

Over an ultrapower of an analytic field we have two valuation rings:
* Actual pointwise integrality, given by the ultrapower of the unit ball ring.
* Coarser, allowing norm `≤ 1 + o(1)`. In the second the residue
  identifies elements differing by *uniformly positive depth*. This
  residue field still has a valuation ring with the remaining fine-scale data.

This file gives an abstract interface keeping the types small to elaborate.
`TwoStageExist` proves existence.

Scope `Wall.Ultra` activates scalar instances by `G.k` on ultrapowers.
Use with a generic `G` or otherwise ensure no overlap with internal
scalar multiplication (avoid `G.k` defeq a `UFrame.Germ` type).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter Function

variable {I : Type} {G : Ground} (F : FieldOver G) (U : UFrame I)

namespace Ultra

scoped instance groundAlgebra {A : Type*} [CommRing A] [Algebra G.k A] :
    Algebra G.k (U.H A) := U.externalAlg _ _

end Ultra

open scoped Ultra

namespace FieldOver

/-- Ultrapower of unit ball ring. -/
abbrev V (F : FieldOver G) (U : UFrame I) := U.H (unitBall F.K)

/-- Generic map of the fine valuation ring. -/
def vIn : F.V U →ₐ[G.k] U.H F.K where
  __ := U.mapHom (unitBall F.K).subtype
  commutes' _ := rfl

/-- Ultimate specialization. -/
def vRes : F.V U →ₐ[G.k] U.H G.k where
  __ := U.mapHom F.residue.toRingHom
  commutes' x := congrArg U.std (F.residue.commutes x)

@[simp, ultra_rule]
lemma vIn_cls (x : I → unitBall F.K) :
    F.vIn U (U.cls x) = U.cls fun i => (x i : F.K) := rfl

@[simp, ultra_rule]
lemma vRes_cls (x : I → unitBall F.K) :
    F.vRes U (U.cls x) = U.cls fun i => F.residue (x i) := rfl

lemma vIn_injective : Injective (F.vIn U) := by
  intro a b
  ultra with i
  exact Subtype.ext

lemma vRes_surjective : Surjective (F.vRes U) := by
  intro a
  ultra with i
  exact ⟨algebraMap _ _ _, F.residue.commutes _⟩

lemma ball_vClosed : VClosed (unitBall F.K) :=
  show VClosed (integers F.K) from VClosed.of_frac F.K

lemma v_vClosed : VClosed (F.V U) := F.ball_vClosed.ultra U

instance : IsLocalHom (F.vRes U) where
  map_nonunit x hx := by
    have hn := hx.ne_zero
    rw [isUnit_iff_exists_inv]
    ultra [hn] with i h
    rw [← isUnit_iff_exists_inv, unitBall.isUnit_iff]
    rw [Ne, F.residue_eq_zero, not_lt] at h
    exact le_antisymm (x.rep i).2 h

/-- Fine valuation ring membership. -/
def integral : U.H F.K → Prop := U.Pred (fun _ a => ‖a‖ ≤ 1)

/-- Coarse valuation ring membership. -/
def soft (z : U.H F.K) : Prop :=
  ∀ c : ℝ, 1 < c → U.Pred (fun _ a => ‖a‖ ≤ c) z

/-- Uniform positive depth. -/
def faint (z : U.H F.K) : Prop :=
  ∃ c : ℝ, c < 1 ∧ U.Pred (fun _ a => ‖a‖ ≤ c) z

@[ultra_rule]
lemma integral_cls (a : I → F.K) :
    F.integral U (U.cls a) ↔ ∀ᶠ i in U.f, ‖a i‖ ≤ 1 := .rfl

lemma soft_cls (a : I → F.K) :
    F.soft U (U.cls a) ↔ ∀ c : ℝ, 1 < c → ∀ᶠ i in U.f, ‖a i‖ ≤ c := .rfl

lemma faint_cls (a : I → F.K) :
    F.faint U (U.cls a) ↔ ∃ c : ℝ, c < 1 ∧ ∀ᶠ i in U.f, ‖a i‖ ≤ c := .rfl

lemma integral_iff (a : U.H F.K) : F.integral U a ↔ a ∈ Set.range (F.vIn U) := by
  change _ ↔ ∃ _, _
  ultra with i
  exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨x, h⟩; rw [← h]; exact x.2⟩

lemma vRes_zero (x : F.V U) :
    F.vRes U x = 0 ↔ U.Pred (fun _ a => ‖a‖ < 1) (F.vIn U x) := by
  ultra with i
  exact F.residue_eq_zero

variable {F U} {a : U.H F.K}

lemma integral.soft (h : F.integral U a) : F.soft U a := by
  intro c hc
  ultra [h] with i h
  exact h.trans hc.le

lemma faint.integral (h : F.faint U a) : F.integral U a := by
  obtain ⟨c, hc, h⟩ := h
  ultra [h] with i h
  exact h.trans hc.le

lemma vIn_integral (x : F.V U) : F.integral U (F.vIn U x) := (F.integral_iff U _).mpr ⟨x, rfl⟩

lemma vRes_zero_of_faint (x : F.V U) (h : F.faint U (F.vIn U x)) : F.vRes U x = 0 := by
  rw [vRes_zero]
  obtain ⟨c, hc, h⟩ := h
  ultra [h] with i h
  exact h.trans_lt hc

lemma integral_or_inv (x : U.H F.K) : F.integral U x ∨ F.integral U x⁻¹ := by
  ultra with i
  rw [norm_inv]
  rcases le_total ‖x.rep i‖ 1 with h|h
  · left; exact h
  · right; exact inv_le_one_of_one_le₀ h

end FieldOver

/-- Two stages of specialization:
```
  V  →  W  →  K*
  ↓     ↓
  O  →  κ
  ↓
  k*
```
Top row is the fine valuation ring included in the coarse one, included
in the ultrapower field. Vertical arrows from top row reduce modulo
uniform positive depth. `κ` is a field (coarse residue), `O` a valuation
ring therein, residue `k*` the ultrapower of `k`. -/
structure TwoStage where
  W : Type
  [wRing : CommRing W]
  [wAlg : Algebra G.k W]
  w_vClosed : VClosed W
  κ : Type
  [κField : Field κ]
  [κAlg : Algebra G.k κ]
  O : Type
  [oRing : CommRing O]
  [oAlg : Algebra G.k O]
  generic : W →ₐ[G.k] U.H F.K
  gen_inj : Injective generic
  gen_mem (x) : x ∈ Set.range generic ↔ F.soft U x
  spec : W →ₐ[G.k] κ
  spec_surj : Surjective spec
  [spec_local : IsLocalHom spec]
  spec_zero (x) : spec x = 0 ↔ F.faint U (generic x)
  coarsen : F.V U →ₐ[G.k] W
  coarsen_eq (x) : generic (coarsen x) = F.vIn U x
  frac : O →ₐ[G.k] κ
  frac_inj : Injective frac
  reduce : F.V U →ₐ[G.k] O
  reduce_eq (x) : frac (reduce x) = spec (coarsen x)
  reduce_surj : Surjective reduce

namespace TwoStage

attribute [instance] wRing wAlg κField κAlg oRing oAlg spec_local
attribute [simp] coarsen_eq reduce_eq

variable {F U} (T : TwoStage F U)

instance : IsDomain T.W := T.w_vClosed.domain
instance : ValuationRing T.W := T.w_vClosed.valuation
instance : CharP T.W G.p := charP_of_injective_algebraMap
  (algebraMap G.k T.W).injective G.p
instance : PerfectRing T.W G.p := T.w_vClosed.perfect _

instance : CharP T.κ G.p := charP_of_injective_algebraMap
  (algebraMap G.k T.κ).injective G.p
instance : IsAlgClosed T.κ := T.w_vClosed.field_quotient T.spec.toRingHom T.spec_surj

lemma coarsen_inj : Injective T.coarsen := by
  intro x y h
  apply F.vIn_injective U
  rw [← T.coarsen_eq, ← T.coarsen_eq, h]

lemma reduce_zero (x) : T.reduce x = 0 ↔ F.faint U (F.vIn U x) := by
  rw [← T.frac_inj.eq_iff, map_zero, reduce_eq, T.spec_zero, coarsen_eq]

lemma integral_of_spec_zero (x) (h : T.spec x = 0) : F.integral U (T.generic x) :=
  ((T.spec_zero _).mp h).integral

lemma range_coarsen (x) :
    x ∈ Set.range T.coarsen ↔ F.integral U (T.generic x) := by
  rw [F.integral_iff]
  simp only [Set.mem_range, ← T.coarsen_eq, T.gen_inj.eq_iff]

lemma exists_glue (x : T.W) (y : T.O) (e : T.spec x = T.frac y) :
    ∃ z : F.V U, T.coarsen z = x ∧ T.reduce z = y := by
  obtain ⟨a, rfl⟩ := T.reduce_surj y
  have he : T.spec (x - T.coarsen a) = 0 := by rw [map_sub, e, reduce_eq, sub_self]
  obtain ⟨b, hb⟩ := (T.range_coarsen _).mpr (T.integral_of_spec_zero _ he)
  have he' : T.coarsen (b + a) = x := by rw [map_add, hb, sub_add_cancel]
  exact ⟨_, he', T.frac_inj (by rw [reduce_eq, he', e])⟩

lemma glue_alg {R : Type*} [CommRing R] [Algebra G.k R] (x : R →ₐ[G.k] T.W) (y : R →ₐ[G.k] T.O)
    (e : ∀ r, T.spec (x r) = T.frac (y r)) :
    ∃ z : R →ₐ[G.k] F.V U, T.coarsen.comp z = x ∧ T.reduce.comp z = y := by
  choose z h₁ h₂ using fun r => T.exists_glue _ _ (e r)
  exact ⟨{
    toFun := z
    map_add' _ _ := T.coarsen_inj (by rw [map_add, h₁, h₁, h₁, map_add])
    map_mul' _ _ := T.coarsen_inj (by rw [map_mul, h₁, h₁, h₁, map_mul])
    map_one' := T.coarsen_inj (by rw [h₁, map_one, map_one])
    map_zero' := T.coarsen_inj (by rw [h₁, map_zero, map_zero])
    commutes' r := T.coarsen_inj (by rw [h₁, AlgHom.commutes, AlgHom.commutes])
  }, AlgHom.ext h₁, AlgHom.ext h₂⟩

lemma exists_section :
    ∃ (s : T.κ →ₐ[G.k] T.W) (t : T.O →ₐ[G.k] F.V U),
      (∀ x, T.spec (s x) = x) ∧ (∀ x, T.reduce (t x) = x) ∧
      ∀ x, T.coarsen (t x) = s (T.frac x) := by
  obtain ⟨s, hs⟩ := T.w_vClosed.residue_section T.spec T.spec_surj
  obtain ⟨t, h₁, h₂⟩ := T.glue_alg (s.comp T.frac) (AlgHom.id _ _) (fun x => hs _)
  exact ⟨s, t, hs, DFunLike.congr_fun h₂, DFunLike.congr_fun h₁⟩

lemma exists_residue : ∃ f : T.O →ₐ[G.k] U.H G.k, ∀ x, f (T.reduce x) = F.vRes U x := by
  obtain ⟨_, t, _, ht, _⟩ := T.exists_section
  refine ⟨(F.vRes U).comp t, fun x => ?_⟩
  rw [AlgHom.comp_apply, ← sub_eq_zero, ← map_sub]
  apply FieldOver.vRes_zero_of_faint
  rw [← T.reduce_zero, map_sub, ht, sub_self]

def residue : T.O →ₐ[G.k] U.H G.k := T.exists_residue.choose

@[simp]
lemma residue_reduce (x) : T.residue (T.reduce x) = F.vRes U x := T.exists_residue.choose_spec x

lemma residue_surj : Surjective T.residue := by
  intro x
  obtain ⟨y, rfl⟩ := F.vRes_surjective U x
  exact ⟨_, T.residue_reduce _⟩

instance : IsLocalHom T.residue where
  map_nonunit x h := by
    obtain ⟨x, rfl⟩ := T.reduce_surj x
    rw [residue_reduce, isUnit_map_iff] at h
    exact h.map _

instance : IsLocalHom T.reduce where
  map_nonunit x h := by
    rw [← isUnit_map_iff (F.vRes U), ← T.residue_reduce]
    exact h.map _

lemma integral_iff (x : T.W) :
    F.integral U (T.generic x) ↔ T.spec x ∈ Set.range T.frac := by
  rw [← T.range_coarsen]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, T.reduce_eq _⟩
  · rintro ⟨y, hy⟩
    obtain ⟨_, ze, _⟩ := T.exists_glue x y hy.symm
    exact ⟨_, ze⟩

lemma frac_or_inv (x : T.κ) : x ∈ Set.range T.frac ∨ x⁻¹ ∈ Set.range T.frac := by
  obtain ⟨a, rfl⟩ := T.spec_surj x
  by_cases h : T.spec a = 0
  · left; rw [h]; exact ⟨0, map_zero _⟩
  rcases FieldOver.integral_or_inv (T.generic a) with ok | ok
  · left; exact (T.integral_iff a).mp ok
  have : IsUnit a := (isUnit_map_iff T.spec a).mp (isUnit_iff_ne_zero.mpr h)
  obtain ⟨b, hab⟩ := this.exists_right_inv
  right
  rw [inv_eq_of_mul_eq_one_right (show T.spec a * T.spec b = 1 by rw [← map_mul, hab, map_one])]
  rw [← T.integral_iff, ← inv_eq_of_mul_eq_one_right
    (show T.generic a * T.generic b = 1 by rw [← map_mul, hab, map_one])]
  exact ok

lemma o_vClosed : VClosed T.O := by
  let S : ValuationSubring T.κ := {
    __ := T.frac.range.toSubring
    mem_or_inv_mem' := T.frac_or_inv }
  have h : VClosed S := VClosed.of_frac T.κ
  exact h.equiv (AlgEquiv.ofInjective _ T.frac_inj).symm.toRingEquiv

instance : IsDomain T.O := T.o_vClosed.domain
instance : ValuationRing T.O := T.o_vClosed.valuation
instance : CharP T.O G.p := charP_of_injective_algebraMap
  (algebraMap G.k T.O).injective G.p
instance : PerfectRing T.O G.p := T.o_vClosed.perfect _

end TwoStage
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
