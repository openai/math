module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Local holomorphic operations

A holomorphic ring (here always local) is a complex algebra with residue map to ℂ,
equipped with operations of germs of holomorphic functions about the value of each
finite tuple. We take joint operations of all arities, including arity zero. They
must be compatible with composition as germs and agree with the ring operations.

The class `HolRing` and its morphisms let us use universal properties of analytic
stalks, even for nonreduced schemes and with many relative morphisms. `HolRing.op`
is total, with value defined to be zero outside the meaningful domain.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.Analytic

class HolRing (A : Type*) [CommRing A] [Algebra ℂ A] where
  /-- Value at the closed point. -/
  value : A →ₐ[ℂ] ℂ
  /-- Apply a holomorphic function to a finite tuple. -/
  op {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A) : A
  op_undefined {ι : Type} [Fintype ι] {f} {v : ι → A} (hf : ¬AnalyticAt ℂ f (value ∘ v)) :
    op f v = 0
  value_op {ι : Type} [Fintype ι] {f} {v : ι → A} (hf : AnalyticAt ℂ f (value ∘ v)) :
    value (op f v) = f (value ∘ v)
  op_congr {ι : Type} [Fintype ι] {f g} {v : ι → A}
      (h : f =ᶠ[𝓝 (value ∘ v)] g) : op f v = op g v
  op_const {ι : Type} [Fintype ι] (c : ℂ) (v : ι → A) :
    op (fun _ => c) v = algebraMap ℂ A c
  op_coord {ι : Type} [Fintype ι] (i : ι) (v : ι → A) :
    op (fun z => z i) v = v i
  op_add {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ} {v : ι → A}
      (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z + g z) v = op f v + op g v
  op_mul {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ} {v : ι → A}
      (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z * g z) v = op f v * op g v
  op_comp {ι κ : Type} [Fintype ι] [Fintype κ]
      {f : (κ → ℂ) → ℂ} {g : (ι → ℂ) → (κ → ℂ)} {v : ι → A}
      (hf : AnalyticAt ℂ f (g (value ∘ v))) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f (g z)) v = op f (fun j => op (fun z => g z j) v)

namespace HolRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] [HolRing A] [HolRing B] [HolRing C]
  {ι κ : Type} [Fintype ι] [Fintype κ]

attribute [simp] op_const op_coord

theorem analyticAt_coord {z : ι → ℂ} (i : ι) :
    AnalyticAt ℂ (fun v => v i) z :=
  (analyticAt_pi_iff (Fm := fun (_ : ι) => ℂ) (f := fun j (v : ι → ℂ) => v j)).mp analyticAt_id i

theorem op_neg {f : (ι → ℂ) → ℂ} {v : ι → A}
    (hf : AnalyticAt ℂ f (value ∘ v)) :
    op (fun z => -f z) v = -op f v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← op_add (f := fun z => -f z) hf.neg hf]
  simp

theorem op_sub {f g : (ι → ℂ) → ℂ} {v : ι → A}
    (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z - g z) v = op f v - op g v := by
  simp only [sub_eq_add_neg]
  rw [op_add (g := fun z => -g z) hf hg.neg, op_neg hg]

theorem op_reindex (r : κ → ι) (f : (κ → ℂ) → ℂ) (v : ι → A)
    (hf : AnalyticAt ℂ f (value ∘ v ∘ r)) :
    op (fun z => f (z ∘ r)) v = op f (v ∘ r) := by
  rw [op_comp (g := fun z => z ∘ r) hf (AnalyticAt.pi fun j => analyticAt_coord (r j))]
  simp only [Function.comp_apply, op_coord]
  rfl

theorem isUnit_iff {x : A} : IsUnit x ↔ value x ≠ 0 := by
  refine ⟨fun hx => (hx.map value).ne_zero, fun h => isUnit_iff_exists_inv.mpr ?_⟩
  let v : Unit → A := fun _ => x
  refine ⟨op (fun z => (z ())⁻¹) v, ?_⟩
  have ha := analyticAt_coord (z := value ∘ v) ()
  have hb : AnalyticAt ℂ (fun z => (z ())⁻¹) (value ∘ v) := ha.inv h
  have he : (fun z => z () * (z ())⁻¹) =ᶠ[𝓝 (value ∘ v)] fun _ => (1 : ℂ) :=
    (ha.continuousAt.eventually_ne h).mono fun _ hz => mul_inv_cancel₀ hz
  simpa [op_mul ha hb] using op_congr he

theorem isLocalRing (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] :
    IsLocalRing A := by
  let := (value (A := A)).toRingHom.domain_nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rw [isUnit_iff, isUnit_iff]
  by_cases h : value x = 0
  · right; rw [map_sub, h, sub_zero, map_one]; exact one_ne_zero
  · exact Or.inl h

instance : IsLocalHom (value (A := A)) where
  map_nonunit _ hu := isUnit_iff.mpr hu.ne_zero

/-- Morphism of holomorphic rings. -/
structure Hom (A B : Type*) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [HolRing A] [HolRing B] extends A →ₐ[ℂ] B where
  value' (x : A) : value (toAlgHom x) = value x
  op' {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A) :
    toAlgHom (op f v) = op f (fun i => toAlgHom (v i))

namespace Hom

theorem toAlgHom_injective : Function.Injective (toAlgHom (A := A) (B := B)) := by
  rintro ⟨f, _⟩ ⟨g, _⟩ rfl
  rfl

instance : FunLike (Hom A B) A B where
  coe φ := φ.toAlgHom
  coe_injective := DFunLike.coe_injective.comp toAlgHom_injective

instance : AlgHomClass (Hom A B) ℂ A B where
  map_add φ := map_add φ.toAlgHom
  map_mul φ := map_mul φ.toAlgHom
  map_one φ := map_one φ.toAlgHom
  map_zero φ := map_zero φ.toAlgHom
  commutes φ := φ.toAlgHom.commutes

@[ext]
theorem ext {φ ψ : Hom A B} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext _ _ h

@[simp]
theorem coe_toAlgHom (φ : Hom A B) : (φ.toAlgHom : A → B) = φ := rfl

@[simp]
theorem value_apply (φ : Hom A B) (x : A) : value (φ x) = value x := φ.value' x

@[simp]
theorem map_op (φ : Hom A B) (f : (ι → ℂ) → ℂ) (v : ι → A) :
    φ (op f v) = op f (fun i => φ (v i)) := φ.op' f v

instance (φ : Hom A B) : IsLocalHom φ where
  map_nonunit x h := isUnit_iff.mpr (by simpa using isUnit_iff.mp h)

def id (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] : Hom A A where
  toAlgHom := .id _ _
  value' _ := rfl
  op' _ _ := rfl

@[simp]
theorem id_apply (x : A) : id A x = x := rfl

def comp (φ : Hom B C) (ψ : Hom A B) : Hom A C where
  toAlgHom := φ.toAlgHom.comp ψ.toAlgHom
  value' _ := by simp
  op' _ _ := by simp

@[simp]
theorem comp_apply (φ : Hom B C) (ψ : Hom A B) (x : A) :
    φ.comp ψ x = φ (ψ x) := rfl

/-- Create a morphism from an algebra hom by proving `op`-compatibility on the domain. -/
def ofAlgHom (φ : A →ₐ[ℂ] B) (hv : ∀ x, value (φ x) = value x)
    (ho : ∀ {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A),
      AnalyticAt ℂ f (value ∘ v) → φ (op f v) = op f (φ ∘ v)) : Hom A B where
  toAlgHom := φ
  value' := hv
  op' f v := by
    by_cases h : AnalyticAt ℂ f (value ∘ v)
    · exact ho f v h
    · rw [op_undefined h, map_zero, op_undefined]
      simpa only [Function.comp_def, hv] using h

end Hom

open scoped Classical in
instance : HolRing ℂ where
  value := AlgHom.id ℂ ℂ
  op f v := if AnalyticAt ℂ f v then f v else 0
  op_undefined h := ite_eq_right h
  value_op h := ite_eq_left h
  op_congr := by
    intro ι _ f g v h
    by_cases hf : AnalyticAt ℂ f v
    · rw [ite_eq_left hf, ite_eq_left (hf.congr h)]
      exact h.eq_of_nhds
    · rw [ite_eq_right hf, ite_eq_right]
      exact fun hg => hf (hg.congr h.symm)
  op_const c v := ite_eq_left analyticAt_const
  op_coord i v := ite_eq_left (analyticAt_coord i)
  op_add hf hg := by
    simp at hf hg
    rw [ite_eq_left hf, ite_eq_left hg, ite_eq_left]
    exact hf.add hg
  op_mul hf hg := by
    simp at hf hg
    rw [ite_eq_left hf, ite_eq_left hg, ite_eq_left]
    exact hf.mul hg
  op_comp := by
    intro ι κ _ _ f g v hf hg
    simp at hf hg
    have hh (j : κ) : AnalyticAt ℂ (fun z => g z j) v := (analyticAt_coord j).fun_comp hg
    simp only [ite_eq_left (hh _)]
    rw [ite_eq_left, ite_eq_left hf]
    exact hf.fun_comp hg

@[simp]
theorem value_complex (z : ℂ) : value z = z := rfl

theorem op_complex {f : (ι → ℂ) → ℂ} {v : ι → ℂ} (hf : AnalyticAt ℂ f v) :
    op f v = f v :=
  value_op (v := v) hf

/-- Residue morphism. -/
def residue (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] : Hom A ℂ :=
  Hom.ofAlgHom value (fun _ => rfl)
    (fun _ _ hf => (value_op hf).trans (op_complex hf).symm)

@[simp]
theorem residue_apply (a : A) : residue A a = value a := rfl

end HolRing

end OAI.NumberTheory.Transcendence.Analytic
