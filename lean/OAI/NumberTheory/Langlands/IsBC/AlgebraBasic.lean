module

public import OAI.NumberTheory.Langlands.IsBC
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Universal property of base change

Working directly with semilinear maps gives the usual universal property, composition,
induction and extensionality without juggling restriction of scalars.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.IsBC

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable {f : M →ₛₗ[σ] N}

lemma id : IsBC (LinearMap.id : M →ₗ[R] M) := by
  intro _ _ _ g
  exact ⟨g, fun _ ↦ rfl, fun _ h ↦ LinearMap.ext h⟩

lemma equiv {N : Type} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsBC e.toLinearMap := by
  intro _ _ _ g
  refine ⟨g ∘ₗ e.symm.toLinearMap, by simp, fun h hh ↦ ?_⟩
  ext n
  simpa using hh (e.symm n)

section Lift

variable {P : Type} [AddCommGroup P] [Module S P]

/-- Universal property of base change. -/
noncomputable def lift (hf : IsBC f) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  (hf g).choose

@[simp]
lemma lift_apply (hf : IsBC f) (g : M →ₛₗ[σ] P) (m : M) :
    hf.lift g (f m) = g m :=
  (hf g).choose_spec.1 m

end Lift

/-- Proving a property closed under sums and multiples reduces to the image. -/
@[elab_as_elim]
lemma inductionOn (hf : IsBC f) {motive : N → Prop} (n : N)
    (mem : ∀ m, motive (f m))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (s : S) x, motive x → motive (s • x)) : motive n := by
  let p : Submodule S N :=
    { carrier := {n | motive n}
      zero_mem' := by simpa using mem 0
      add_mem' := add _ _
      smul_mem' := fun s _ ↦ smul s _ }
  let g := hf.lift (f.codRestrict p mem)
  have eq : p.subtype ∘ₗ g = LinearMap.id :=
    (hf f).unique (by simp [g]) (fun _ ↦ rfl)
  have : n = (g n).1 := DFunLike.congr_fun eq.symm n
  rw [this]
  exact (g n).2

lemma ext {P : Type} [AddCommGroup P] [Module T P] {τ : S →+* T} (hf : IsBC f)
    {g h : N →ₛₗ[τ] P} (eq : ∀ m, g (f m) = h (f m)) :
    g = h := by
  ext n
  induction n using hf.inductionOn with
  | mem => apply eq
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul _ _ hx => rw [map_smulₛₗ, map_smulₛₗ, hx]

variable {P : Type} [AddCommGroup P] [Module T P]
variable {τ : S →+* T} {ρ : R →+* T}

section

/-- Semilinear universal property. -/
lemma exists_liftₛₗ (hf : IsBC f) (τ : S →+* T) [RingHomCompTriple σ τ ρ]
    (g : M →ₛₗ[ρ] P) : ∃ h : N →ₛₗ[τ] P, ∀ m, h (f m) = g m := by
  let := Module.compHom P τ
  let g' : M →ₛₗ[σ] P :=
    { g with
      map_smul' := fun r m ↦ by
        change g (r • m) = τ (σ r) • g m
        rw [map_smulₛₗ, RingHomCompTriple.comp_apply] }
  exact ⟨{ hf.lift g' with map_smul' := fun s n ↦ (hf.lift g').map_smul s n }, hf.lift_apply g'⟩

/-- The unique lift through a base change map, semilinear in a second ring map. -/
noncomputable def liftₛₗ (hf : IsBC f) (τ : S →+* T) [RingHomCompTriple σ τ ρ]
    (g : M →ₛₗ[ρ] P) : N →ₛₗ[τ] P :=
  (hf.exists_liftₛₗ τ g).choose

@[simp]
lemma liftₛₗ_apply (hf : IsBC f) (τ : S →+* T) [RingHomCompTriple σ τ ρ]
    (g : M →ₛₗ[ρ] P) (m : M) : hf.liftₛₗ τ g (f m) = g m :=
  (hf.exists_liftₛₗ τ g).choose_spec m

end

section Comp

variable [RingHomCompTriple σ τ ρ] {g : N →ₛₗ[τ] P}

lemma comp (hg : IsBC g) (hf : IsBC f) :
    IsBC (g.comp f : M →ₛₗ[ρ] P) := by
  intro _ _ _ k
  obtain ⟨k', hk'⟩ := hf.exists_liftₛₗ τ k
  refine ⟨hg.lift k', by simpa, fun u hu ↦ ?_⟩
  apply hg.ext
  suffices u.comp g = k' by simp [← this]
  exact hf.ext fun m ↦ (hu m).trans (hk' m).symm

lemma of_comp (hf : IsBC f) (hgf : IsBC (g.comp f : M →ₛₗ[ρ] P)) :
    IsBC g := by
  intro _ _ _ k
  obtain ⟨k', h, hu⟩ := hgf (k.comp f)
  have : k'.comp g = k := hf.ext h
  exact ⟨k', DFunLike.congr_fun this, fun u eq ↦ hu u fun m ↦ eq (f m)⟩

lemma comp_iff (hf : IsBC f) :
    IsBC (g.comp f : M →ₛₗ[ρ] P) ↔ IsBC g :=
  ⟨hf.of_comp, fun hg ↦ hg.comp hf⟩

end Comp

section

variable {P : Type} [AddCommGroup P] [Module S P]
variable {g : M →ₛₗ[σ] P}

/-- Canonical isomorphism comparing two base changes of the same module. -/
noncomputable def compare (hf : IsBC f) (hg : IsBC g) : N ≃ₗ[S] P :=
  .ofLinearMap (hf.lift g) (hg.lift f)
    (hg.ext <| by simp)
    (hf.ext <| by simp)

@[simp]
lemma compare_apply (hf : IsBC f) (hg : IsBC g) (m : M) :
    hf.compare hg (f m) = g m :=
  hf.lift_apply ..

lemma bijective_lift (hf : IsBC f) (hg : IsBC g) : Function.Bijective (hf.lift g) :=
  (hf.compare hg).bijective

lemma bijective_iff {u : N →ₗ[S] P} : IsBC u ↔ Function.Bijective u := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ equiv (.ofBijective u hu)⟩
  convert (id.compare hu).bijective using 1
  ext n
  exact (id.compare_apply hu n).symm

lemma iff_bijective_lift (hf : IsBC f) : IsBC g ↔ Function.Bijective (hf.lift g) := by
  rw [← bijective_iff, ← hf.comp_iff,
    show (hf.lift g).comp f = g from LinearMap.ext (hf.lift_apply _)]

end

end OAI.NumberTheory.Langlands.IsBC
