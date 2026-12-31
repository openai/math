module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StableWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic

/-!
# Pullback on stable vectors

A system of scores acts by translating rational actions. This induces
a scaled unitary pullback on stable height vectors. This file defines
the translations, pullback specification and action on wire vectors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Forms Shadow CategoryTheory TimeGroup
open scoped Ac

variable {k : Type} [Field k] {G : Ground} {A : Arena G}
  {R : CommAlgCat.{0} k}

namespace Wires

variable (W : Wires A k) [W.Laws] {X : W.C}

/-- Translate rational action. -/
def translate (z : G.Z) (ρ : R →ₐ[k] W.End X)
    (hr : (W.meter X).Rational ρ) : R →ₐ[k] W.End X where
  toFun x := KEnd.hom.symm (W.tr z (KEnd.hom (ρ x)))
  map_zero' := by simp [tr]
  map_add' x y := by
    rw [map_add, map_add]
    rw [← map_add KEnd.hom.symm]
    exact congrArg _ (W.score.tr_add z (hr x) (hr y))
  map_mul' x y := by
    refine KEnd.ext ?_
    rw [map_mul, KEnd.hom_mul, KEnd.hom_mul]
    simpa only [RingEquiv.apply_symm_apply] using W.seq.tr z (hr y) (hr x)
  map_one' := by
    apply KEnd.ext
    rw [map_one, RingEquiv.apply_symm_apply]
    have h := W.score.tr_clear z (W.clear_scalar 1 X)
    rw [W.scalar_one] at h
    exact h
  commutes' a := by
    apply KEnd.ext
    simpa using W.score.tr_clear z (W.clear_scalar a X)

lemma hom_translate (z) {ρ : R →ₐ[k] W.End X} (hr : (W.meter X).Rational ρ) (x : R) :
    KEnd.hom (W.translate z ρ hr x) = W.score.tr z (KEnd.hom (ρ x)) := rfl

lemma translate_rat (z) {ρ : R →ₐ[k] W.End X} (hr : (W.meter X).Rational ρ) :
    (W.meter X).Rational (W.translate z ρ hr) :=
  fun x => W.score.rat_tr z (hr x)

end Wires

namespace Scores
variable {U : Type} {P : Pool U} {d : Model k P}
  (s : Scores A d.R)

section
variable [s.Play d]

/-- Translate rational action. -/
def translate (z : G.Z) (ρ : R →ₐ[k] d.R)
    (hr : (s.meter k).Rational ρ) : R →ₐ[k] d.R where
  toFun x := s.tr z (ρ x)
  map_zero' := by simp
  map_add' x y := by rw [map_add, s.tr_add z (hr x) (hr y)]
  map_mul' x y := by rw [map_mul, s.mul.tr z (hr x) (hr y)]
  map_one' := by simpa using s.tr_clear z (s.clear_algebraMap 1)
  commutes' a := by simpa using s.tr_clear z (s.clear_algebraMap a)

lemma translate_apply (z) {ρ : R →ₐ[k] d.R} (hr : (s.meter k).Rational ρ) (x : R) :
    s.translate z ρ hr x = s.tr z (ρ x) := rfl

lemma translate_rat (z) {ρ : R →ₐ[k] d.R} (hr : (s.meter k).Rational ρ) :
    (s.meter k).Rational (s.translate z ρ hr) :=
  fun x => s.rat_tr z (hr x)

end

variable [Points k]
local notation "H" => Meter.St d (s.meter k)

/-- Induced pullback specification at z. -/
structure IsStPull (z : G.Z) (f : H →L[ℂ] H) : Prop where
  norm (x : H) : ‖f x‖ = √(scale z) * ‖x‖
  pull_v {R : CommAlgCat.{0} k} {ρ σ : R →ₐ[k] d.R} (hr : (s.meter k).Rational ρ)
      (h : ∀ x, σ x = s.tr z (ρ x)) (p : Phi R) :
    f ((s.meter k).v d ρ p) = (s.meter k).v d σ p

open Classical in
def stPull (z : G.Z) : H →L[ℂ] H :=
  if h : ∃ f, s.IsStPull z f then h.choose else 0

class HasStPull : Prop where
  spec (z) : s.IsStPull z (s.stPull z)

lemma hasStPull_of (h : ∀ z, ∃ f, s.IsStPull z f) : s.HasStPull where
  spec z := by rw [stPull, dite_eq_left (h z)]; exact (h z).choose_spec

variable [s.HasStPull]

lemma norm_stPull (z) (x : H) : ‖s.stPull z x‖ = √(scale z) * ‖x‖ :=
  (HasStPull.spec z).norm _

lemma stPull_v (z) {ρ σ : R →ₐ[k] d.R} (hr : (s.meter k).Rational ρ)
    (h : ∀ x, σ x = s.tr z (ρ x)) (p : Phi R) :
    s.stPull z ((s.meter k).v d ρ p) = (s.meter k).v d σ p :=
  (HasStPull.spec z).pull_v hr h p

variable [s.Play d] [(s.meter k).HasSt d]

lemma stPull_one (x : H) : s.stPull 1 x = x := by
  refine closure_minimal ?_ (isClosed_eq (s.stPull 1).continuous continuous_id)
    ((s.meter k).dense_v d x)
  rintro _ ⟨R, ρ, hr, p, rfl⟩
  exact s.stPull_v _ hr (fun x => (s.tr_one (hr x)).symm) p

lemma stPull_mul (z w) (x : H) : s.stPull (z*w) x = s.stPull w (s.stPull z x) := by
  refine closure_minimal ?_
    (isClosed_eq (s.stPull (z*w)).continuous
      ((s.stPull w).continuous.comp (s.stPull z).continuous)) ((s.meter k).dense_v d x)
  rintro _ ⟨R, ρ, hr, p, rfl⟩
  rw [Set.mem_ofPred, Function.comp_apply, s.stPull_v z hr (s.translate_apply z hr),
    s.stPull_v w (s.translate_rat z hr) (s.translate_apply w (s.translate_rat z hr))]
  exact s.stPull_v _ hr (fun x => (s.tr_mul z w (hr x)).symm) p

end Scores

namespace Wires.Frame
variable [Points k] {W : Wires A k} [W.Laws]
  {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}

omit [Points k] in
lemma Good.place_rat (h : F.Good s) (w : P.Word) {ρ : R →ₐ[k] W.End w.obj}
    (hr : (W.meter w.obj).Rational ρ) :
    (s.meter k).Rational ((h.toSound.place w).comp ρ) :=
  fun x => (h.pres w).rat_iff.mpr (hr x)

lemma Good.stPull_vWire [s.HasStPull] (h : F.Good s) {X} (hX : 0 < W.size X)
    (z) {ρ : R →ₐ[k] W.End X} (hr : (W.meter X).Rational ρ) (p : Phi R) :
    s.stPull z (F.vWire (s.meter k) X ρ p) =
      F.vWire (s.meter k) X (W.translate z ρ hr) p := by
  simp only [vWire, dite_eq_left h.toSound, dite_eq_left hX]
  split
  next hi =>
    apply s.stPull_v _ (h.place_rat _ hr)
    let w := P.single _ _ hi.choose_spec
    exact fun x => ((h.pres w).tr z (hr x)).symm
  next => simp
