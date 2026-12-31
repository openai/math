module

public import OAI.Analysis.Langlands.IsSignal.SignalBasic

/-!
# Bundled signals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open scoped ComplexConjugate


variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]


def readingSub (R : X → X → Prop) : Submodule ℂ (X → ℂ) where
  carrier := {f | IsSignal f ∧ ∀ ⦃x y⦄, R x y → f x = f y}
  zero_mem' := ⟨.zero, fun _ _ _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun _ _ h => congrArg₂ (·+·) (hf.2 h) (hg.2 h)⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun _ _ h => congrArg (c • ·) (hf.2 h)⟩

def Reading (R : X → X → Prop) := ↥(readingSub R)

namespace Reading

variable {R : X → X → Prop}

instance : AddCommGroup (Reading R) := inferInstanceAs (AddCommGroup (readingSub R))
instance : Module ℂ (Reading R) := inferInstanceAs (Module ℂ (readingSub R))
instance : Module ℝ (Reading R) := inferInstanceAs (Module ℝ (readingSub R))
instance : IsScalarTower ℝ ℂ (Reading R) := inferInstanceAs (IsScalarTower ℝ ℂ (readingSub R))

instance : FunLike (Reading R) X ℂ where
  coe f := f.1
  coe_injective _ _ := Subtype.ext

def mk (f : X → ℂ) (hs : IsSignal f) (hr : ∀ ⦃x y⦄, R x y → f x = f y) :
    Reading R := ⟨f, hs, hr⟩

@[simp] lemma coe_mk (f : X → ℂ) (hs : IsSignal f) (hr : ∀ ⦃x y⦄, R x y → f x = f y) :
    ⇑(mk f hs hr) = f := rfl

variable (f g : Reading R)

lemma signal : IsSignal (f : X → ℂ) := f.2.1
lemma same {x y} (h : R x y) : f x = f y := f.2.2 h
@[fun_prop] lemma measurable : Measurable f := f.signal.measurable

@[ext] lemma ext (e : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ e

@[simp] lemma coe_zero : ⇑(0 : Reading R) = 0 := rfl
@[simp] lemma coe_add : ⇑(f+g) = ⇑f + g := rfl
@[simp] lemma coe_sub : ⇑(f-g) = ⇑f - g := rfl
@[simp] lemma coe_neg : ⇑(-f) = -⇑f := rfl
@[simp] lemma coe_smul (c : ℂ) : ⇑(c • f) = c • ⇑f := rfl
@[simp] lemma coe_real_smul (c : ℝ) : ⇑(c • f) = c • ⇑f := rfl

def valLinear : Reading R →ₗ[ℂ] X → ℂ := (readingSub R).subtype

@[simp] lemma coe_sum {α} (s : Finset α) (F : α → Reading R) :
    ⇑(∑ i ∈ s, F i) = ∑ i ∈ s, ⇑(F i) := map_sum valLinear F s

instance : Star (Reading R) where
  star f := mk (fun x => conj (f x)) (f.signal.map (by fun_prop) (by simp))
    (fun _ _ h => congrArg _ (f.same h))

@[simp] lemma coe_star : ⇑(star f) = star ⇑f := rfl

instance : StarAddMonoid (Reading R) where
  star_involutive f := DFunLike.coe_injective (by simp)
  star_add f g := DFunLike.coe_injective (by simp)

instance : StarModule ℂ (Reading R) where
  star_smul c f := DFunLike.coe_injective (by simp)

end Reading

lemma compactSignal {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [CompactSpace Y] {f : Y → ℂ} (h : Continuous f) : IsSignal f :=
  .of_continuous h (HasCompactSupport.of_compactSpace _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
