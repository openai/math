module

public import Mathlib.Algebra.Algebra.Operations

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

variable {R : Type*} [Semiring R]
variable (S : Type*) [Semiring S]

section Module

variable {X Y : Type*} [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module S Y]

/-- Span the image over the target scalars. -/
def expand (f : X → Y) (M : Submodule R X) : Submodule S Y :=
  Submodule.span S (f '' (M : Set X))

theorem mem_expand (f : X → Y) {M : Submodule R X} {x : X} (h : x ∈ M) :
    f x ∈ expand S f M :=
  Submodule.subset_span ⟨x, h, rfl⟩

theorem expand_mono {M M' : Submodule R X} (f : X → Y) (h : M ≤ M') :
    expand S f M ≤ expand S f M' :=
  Submodule.span_mono (Set.image_mono h)

variable {S}

theorem expand_le {f : X → Y} {M : Submodule R X} {N : Submodule S Y} :
    expand S f M ≤ N ↔ ∀ x ∈ M, f x ∈ N :=
  Submodule.span_le.trans (Set.image_subset_iff)

theorem expand_eq_map {σ : R →+* S} [RingHomSurjective σ]
    (f : X →ₛₗ[σ] Y) (M : Submodule R X) :
    expand S f M = M.map f := by
  apply le_antisymm
  · exact expand_le.mpr fun _ h => Submodule.mem_map.mpr ⟨_, h, rfl⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact mem_expand _ _ hx

theorem expand_id (M : Submodule R X) : expand R (fun x => x) M = M :=
  le_antisymm (expand_le.mpr fun _ h => h) (fun _ h => mem_expand R (fun x => x) h)

theorem expand_le_iff {σ : R →+* S} {M : Submodule R X}
    {N : Submodule S Y} (f : X →ₛₗ[σ] Y) :
    expand S f M ≤ N ↔ M ≤ N.comap f :=
  expand_le

variable {T Z : Type*} [Semiring T] [AddCommMonoid Z] [Module T Z]

theorem expand_expand (f : X → Y) {τ : S →+* T} (g : Y →ₛₗ[τ] Z) (M : Submodule R X) :
    expand T g (expand S f M) = expand T (fun x => g (f x)) M :=
  eq_of_forall_ge_iff fun _ => by rw [expand_le_iff g, expand_le, expand_le]; rfl

end Module

section Algebra

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {X Y : Type*} [Semiring X] [Algebra R X] [Semiring Y] [Algebra S Y]

variable (S)

theorem expand_mul (f : X →+* Y) (M N : Submodule R X) :
    expand S f (M * N) = expand S f M * expand S f N := by
  apply le_antisymm
  · refine expand_le.mpr fun x hx =>
      Submodule.mul_induction_on (C := fun x => f x ∈ expand S f M * expand S f N) hx ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      exact Submodule.mul_mem_mul (mem_expand S f ha) (mem_expand S f hb)
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  · unfold expand
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, Submodule.mul_mem_mul hx hy, map_mul f _ _⟩

theorem expand_one (f : X →+* Y) (φ : R →+* S)
    (h : ∀ r, f (algebraMap R X r) = algebraMap S Y (φ r)) :
    expand S f (1 : Submodule R X) = 1 := by
  apply le_antisymm
  · refine expand_le.mpr fun x hx => ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
    exact Submodule.mem_one.mpr ⟨_, (h r).symm⟩
  · rw [Submodule.one_le]
    have e : (1 : X) ∈ (1 : Submodule R X) := Submodule.one_le.mp le_rfl
    simpa using mem_expand S f e

end Algebra

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
