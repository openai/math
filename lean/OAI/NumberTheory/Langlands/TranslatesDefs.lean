module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Translation representation

For observables on a group, especially Frobenius class functions as in P7
(class-height, incidence). We use right translation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {k G : Type} [Field k] [Group G]

/-- Right translate: `(rightTranslate g f) x = f (x*g)`. -/
def rightTranslate (g : G) : Module.End k (G → k) where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear span of right translates. -/
def translateSpan (f : G → k) : Submodule k (G → k) :=
  Submodule.span k (Set.range fun g => rightTranslate g f)

def FiniteTranslates (f : G → k) : Prop :=
  FiniteDimensional k (translateSpan f)

theorem rightTranslate_apply (g : G) (f : G → k) (x : G) :
    rightTranslate g f x = f (x * g) := rfl

theorem rightTranslate_mul (g h : G) (f : G → k) :
    rightTranslate (g * h) f = rightTranslate g (rightTranslate h f) := by
  funext x
  simp only [rightTranslate_apply, mul_assoc]

theorem rightTranslate_one (f : G → k) : rightTranslate 1 f = f := by
  funext x
  rw [rightTranslate_apply, mul_one]

theorem rightTranslate_mem (f : G → k) (g : G) :
    rightTranslate g f ∈ translateSpan f :=
  Submodule.subset_span ⟨g, rfl⟩

theorem mem_translateSpan (f : G → k) : f ∈ translateSpan f := by
  simpa only [rightTranslate_one] using rightTranslate_mem f 1

variable {f : G → k}

theorem translateSpan_le {S : Submodule k (G → k)} :
    translateSpan f ≤ S ↔ ∀ g, rightTranslate g f ∈ S := by
  refine ⟨fun h g => h (rightTranslate_mem f g), fun h => ?_⟩
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h)

theorem rightTranslate_mem_of_mem {u : G → k} (h : u ∈ translateSpan f) (g : G) :
    rightTranslate g u ∈ translateSpan f := by
  suffices translateSpan f ≤ (translateSpan f).comap (rightTranslate g) from this h
  apply translateSpan_le.mpr
  intro x
  rw [Submodule.mem_comap, ← rightTranslate_mul]
  exact rightTranslate_mem _ _

/-- Translation representation on `translateSpan`. -/
@[instance_reducible]
def translateRep (h : FiniteTranslates f) : FRep k G where
  V := translateSpan f
  finite := h
  ρ := {
    toFun g := (rightTranslate g).restrict fun _ hx => rightTranslate_mem_of_mem hx _
    map_one' := LinearMap.ext (fun _ => Subtype.ext (rightTranslate_one _))
    map_mul' _ _ := LinearMap.ext (fun _ => Subtype.ext (rightTranslate_mul ..))
  }

theorem translateRep_apply (h : FiniteTranslates f) (g : G) (u : translateSpan f) (x : G) :
    ((translateRep h).ρ g u).val x = u.val (x * g) := rfl

end OAI.NumberTheory.Langlands
