module

public import OAI.NumberTheory.Transcendence.Curves.Paths.Quotient


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals
open Curves

/-- Linearized path classes through degree n inclusive. -/
def TruncatedPath (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]
    (x y : X) (n : ℕ) := PathQuotient R x y n

namespace TruncatedPath

variable {R S : Type*} [CommRing R] [CommRing S]
variable {X : Type*} [TopologicalSpace X] {x y : X} {i j n : ℕ}

instance : AddCommGroup (TruncatedPath R x y n) :=
  inferInstanceAs (AddCommGroup (PathQuotient R x y n))
instance : Module R (TruncatedPath R x y n) :=
  inferInstanceAs (Module R (PathQuotient R x y n))

def project (n : ℕ) : PathModule R x y →ₗ[R] TruncatedPath R x y n := PathQuotient.project n

lemma project_surjective : Function.Surjective
    (project n : PathModule R x y →ₗ[R] _) :=
  Submodule.mkQ_surjective _

lemma ker_project : LinearMap.ker
    (project n : PathModule R x y →ₗ[R] _) = PathModule.right R x y (n+1) :=
  Submodule.ker_mkQ _

/-- Image of a path. -/
def of (R : Type*) [CommRing R] (n : ℕ) (p : πpath x y) : TruncatedPath R x y n :=
  project n (PathModule.of R p)

@[simp] lemma project_of (p : πpath x y) :
    project n (PathModule.of R p) = of R n p := rfl

@[elab_as_elim] theorem induction {P : TruncatedPath R x y n → Prop}
    (zero : P 0)
    (add : ∀ u v, P u → P v → P (u + v))
    (smul : ∀ (r : R) u, P u → P (r • u))
    (of : ∀ p : πpath x y, P (of R n p))
    (t : TruncatedPath R x y n) : P t := by
  obtain ⟨u, rfl⟩ := project_surjective t
  induction u using PathModule.induction with
  | zero => simpa
  | add _ _ h₁ h₂ => rw [map_add]; exact add _ _ h₁ h₂
  | smul _ _ h => rw [map_smul]; exact smul _ _ h
  | path p => exact of p

lemma span_of : Submodule.span R (Set.range (of R n : πpath x y → _)) = ⊤ := by
  refine top_unique (fun u hu => ?_)
  clear hu
  induction u using induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul _ _ h => exact Submodule.smul_mem _ _ h
  | of p => exact Submodule.subset_span (Set.mem_range_self _)

lemma ext {σ : R →+* S} {M : Type*} [AddCommMonoid M] [Module S M]
    {f g : TruncatedPath R x y n →ₛₗ[σ] M} (h : ∀ p, f (of R n p) = g (of R n p)) :
    f = g :=
  LinearMap.ext fun u => by induction u using induction <;> simp [*, map_smulₛₗ]

/-! ## Prepended differences -/

open PathModule hiding of

/-- Operator prepending (l − identity). -/
def prependDiff (l : πpath x x) : PathModule R x y →ₗ[R] PathModule R x y :=
  comp.flip (PathModule.of R l) - LinearMap.id

@[simp] lemma prependDiff_of (l : πpath x x) (p : πpath x y) :
    prependDiff l (PathModule.of R p) = PathModule.of R (l.trans p) - PathModule.of R p := by
  simp [prependDiff]

lemma prependDiff_apply (l : πpath x x) (u : PathModule R x y) :
    prependDiff l u = comp u (PathModule.of R l - PathModule.of R (.refl x)) := by
  simp [prependDiff]

lemma right_zero : right R x y 0 = ⊤ := by
  refine top_unique fun u _ =>
    Submodule.subset_span ⟨u, PathModule.of R (.refl x), ?_, by simp⟩
  simp [Submodule.pow_zero]

lemma of_refl_eq (R : Type*) [CommRing R] :
    LoopAlgebra.of R x (.refl x : πpath x x) = 1 :=
  map_one (LoopAlgebra.of R x)

lemma prependDiff_mem (l : πpath x x) {u : PathModule R x y} (hu : u ∈ right R x y i) :
    prependDiff l u ∈ right R x y (i+1) := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u,v,hv,rfl⟩ := h
    rw [prependDiff_apply, comp_assoc]
    refine Submodule.subset_span ⟨_,_,?_,rfl⟩
    rw [Submodule.pow_succ, toLoopAlgebra_comp, map_sub, toLoopAlgebra_of,
      toLoopAlgebra_of, of_refl_eq]
    exact Ideal.mul_mem_mul hv (LoopAlgebra.of_sub_mem _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

private lemma diff_in_span (u : PathModule R x x)
    (P : Submodule R (PathModule R x x))
    (h : ∀ l, PathModule.of R l - PathModule.of R (.refl x) ∈ P) :
    u - LoopAlgebra.augmentation (toLoopAlgebra u) • PathModule.of R (.refl x) ∈ P := by
  induction u using PathModule.induction with
  | zero => simp
  | add u v h k =>
    rw [map_add, map_add, add_smul, add_sub_add_comm]
    exact P.add_mem h k
  | smul r u ih =>
    rw [map_smul, map_smul, smul_assoc, ← smul_sub]
    exact P.smul_mem _ ih
  | path p => simpa using h p

lemma right_succ_le (P : Submodule R (PathModule R x y)) :
    right R x y (i+1) ≤ P ↔
      ∀ l, right R x y i ≤ P.comap (prependDiff l) := by
  refine ⟨fun h l u hu => h (prependDiff_mem l hu), fun h => ?_⟩
  rw [right, Submodule.span_le]
  rintro _ ⟨u,v,hv,rfl⟩
  change comp u v ∈ P
  rw [← toLoopAlgebra.symm_apply_apply v]
  rw [Submodule.pow_succ] at hv
  refine Submodule.mul_induction_on hv ?_ ?_
  swap
  · intro _ _ h k
    rw [map_add, map_add]
    exact P.add_mem h k
  · intro a ha b hb
    obtain ⟨v,rfl⟩ := toLoopAlgebra.surjective a
    obtain ⟨w,rfl⟩ := toLoopAlgebra.surjective b
    rw [← toLoopAlgebra_comp, LinearEquiv.symm_apply_apply, ← comp_assoc]
    change w ∈ P.comap (comp (comp u v))
    change LoopAlgebra.augmentation _ = 0 at hb
    simpa [hb] using diff_in_span w (P.comap (comp (comp u v))) (fun l => by
      rw [Submodule.mem_comap, ← prependDiff_apply]
      exact h l (Submodule.subset_span ⟨u,v,ha,rfl⟩))

/-! ## Degree predicate -/

variable {M : Type*} [AddCommGroup M]

def DegreeLT : ℕ → (πpath x y → M) → Prop
  | 0, f => ∀ p, f p = 0
  | i+1, f => ∀ l : πpath x x, DegreeLT i fun p => f (l.trans p) - f p

lemma degreeLT_iff {f : πpath x y → M} [Module R M]
    (d : PathModule R x y →ₗ[R] M)
    (e : ∀ p, d (PathModule.of R p) = f p) :
    DegreeLT i f ↔ right R x y i ≤ LinearMap.ker d := by
  induction i generalizing d f with
  | zero =>
    rw [DegreeLT, right_zero, top_le_iff, LinearMap.ker_eq_top]
    refine ⟨fun h => LinearMap.ext fun u => ?_, ?_⟩
    · induction u using PathModule.induction <;> simp [*]
    · rintro rfl; simpa [eq_comm] using e
  | succ i ih =>
    rw [DegreeLT, right_succ_le]
    exact forall_congr' fun l => ih (d.comp (prependDiff l)) (by simp [e])

lemma degreeLT_of : DegreeLT (n+1) (of R n : πpath x y → _) :=
  (degreeLT_iff (project n) (fun _ => rfl)).mpr ker_project.ge

def lift [Module R M] (f : πpath x y → M) (h : DegreeLT (n+1) f) :
    TruncatedPath R x y n →ₗ[R] M :=
  (right R x y (n+1)).liftQ (Finsupp.linearCombination R f)
    ((degreeLT_iff _ (by simp [PathModule.of])).mp h)

@[simp] lemma lift_of [Module R M] (f : πpath x y → M) (h : DegreeLT (n+1) f)
    (p : πpath x y) :
    lift f h (of R n p) = f p := by
  change Finsupp.linearCombination R f (Finsupp.single p 1) = _
  simp

def liftₛₗ (σ : R →+* S) [Module S M] (f : πpath x y → M) (h : DegreeLT (n+1) f) :
    TruncatedPath R x y n →ₛₗ[σ] M :=
  letI := Module.compHom M σ
  let d : TruncatedPath R x y n →ₗ[R] M := lift f h
  { toFun := d
    map_add' := map_add d
    map_smul' := map_smul d }

@[simp] lemma liftₛₗ_of (σ : R →+* S) [Module S M] (f : πpath x y → M) (h : DegreeLT (n+1) f)
    (p : πpath x y) :
    liftₛₗ σ f h (of R n p) = f p :=
  letI := Module.compHom M σ
  lift_of (R := R) f h p

attribute [local irreducible] TruncatedPath

namespace DegreeLT

variable {N : Type*} [AddCommGroup N]
variable {f g : πpath x y → M}

lemma diff (h : DegreeLT (i+1) f) (l : πpath x x) :
    DegreeLT i (fun p => f (l.trans p) - f p) := by
  rw [DegreeLT] at h
  exact h l

lemma zero : DegreeLT i (fun _ : πpath x y => (0:M)) := by
  induction i <;> simp [DegreeLT, *]

lemma congr (h : DegreeLT i f) (e : ∀ p, f p = g p) : DegreeLT i g :=
  (funext e) ▸ h

lemma const (u : M) : DegreeLT (i+1) (fun _ : πpath x y => u) := by
  rw [DegreeLT]
  simpa only [sub_self] using fun _ => zero

lemma mono (h : DegreeLT i f) (e : i ≤ j) : DegreeLT j f := by
  induction i generalizing f j with
  | zero =>
    rw [DegreeLT] at h
    exact zero.congr fun _ => (h _).symm
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [DegreeLT]
      exact fun _ => ih (h.diff _) (by omega)

lemma add (h : DegreeLT i f) (k : DegreeLT i g) :
    DegreeLT i (fun p => f p + g p) := by
  induction i generalizing f g with
  | zero => rw [DegreeLT] at *; simp [*]
  | succ i ih =>
    rw [DegreeLT]
    intro l
    exact (ih (h.diff l) (k.diff l)).congr fun p => (add_sub_add_comm ..).symm

lemma post {A : Type*} [FunLike A M N] [AddMonoidHomClass A M N]
    (h : DegreeLT i f) (a : A) :
    DegreeLT i (fun p => a (f p)) := by
  induction i generalizing f with
  | zero => rw [DegreeLT] at *; simp [*]
  | succ i ih =>
    rw [DegreeLT]
    exact fun l => (ih (h.diff l)).congr fun p => map_sub a _ _

variable {Y : Type*} [TopologicalSpace Y] {a b : Y}

/-- Pull back along an equivariant map of path classes. -/
lemma pre (h : DegreeLT i f) (k : πpath a b → πpath x y)
    (e : ∀ l : πpath a a, ∃ l' : πpath x x, ∀ p, k (l.trans p) = l'.trans (k p)) :
    DegreeLT i (fun p => f (k p)) := by
  induction i generalizing f with
  | zero => rw [DegreeLT] at *; simp [*]
  | succ i ih =>
    rw [DegreeLT]
    intro l
    obtain ⟨l', hl⟩ := e l
    simpa only [hl] using ih (h.diff l')

lemma prepend {z : X} (h : DegreeLT i f) (p : πpath x z) :
    DegreeLT i (fun q => f (p.trans q)) :=
  h.pre _ fun l => ⟨p.trans (l.trans p.symm), by simp⟩

lemma append {z : X} (h : DegreeLT i f) (q : πpath z y) :
    DegreeLT i (fun p => f (p.trans q)) :=
  h.pre _ fun l => ⟨l, by simp⟩

lemma eq_of_one (h : DegreeLT 1 f) (p q : πpath x y) : f p = f q := by
  rw [DegreeLT] at h
  have e := h (p.trans q.symm)
  rw [DegreeLT] at e
  simpa [sub_eq_zero] using e q

lemma diff_right (h : DegreeLT (i+1) f) (l : πpath y y) :
    DegreeLT i (fun p => f (p.trans l) - f p) := by
  induction i generalizing f with
  | zero =>
    rw [DegreeLT]
    exact fun p => sub_eq_zero.mpr (h.eq_of_one _ _)
  | succ i ih =>
    rw [DegreeLT]
    intro l'
    refine (ih (h.diff l')).congr fun p => ?_
    simp only [Path.Homotopic.Quotient.trans_assoc]
    exact sub_sub_sub_comm ..

lemma rev (h : DegreeLT i f) : DegreeLT i (fun p => f p.symm) := by
  induction i generalizing f with
  | zero => rw [DegreeLT] at *; simp [*]
  | succ i ih =>
    rw [DegreeLT]
    intro l
    simpa using ih (h.diff_right l.symm)

variable [Module R M] [Module R N]

lemma hom_test {f : πpath x y → TruncatedPath R a b n →ₗ[R] M}
    (h : ∀ q, DegreeLT i (fun p => f p (of R n q))) :
    DegreeLT i f := by
  induction i generalizing f with
  | zero =>
    rw [DegreeLT]
    intro p
    refine ext fun q => ?_
    have e := h q
    rw [DegreeLT] at e
    exact e p
  | succ i ih =>
    rw [DegreeLT]
    exact fun l => ih fun q => (h q).diff l

/-- Products: degree adds. We use strict bounds, allowing 0. -/
lemma bilinear {L : Type*} [AddCommGroup L] [Module R L] {g : πpath x y → N}
    (h : DegreeLT i f) (k : DegreeLT j g) (d : M →ₗ[R] N →ₗ[R] L) (e : i+j ≤ n+1) :
    DegreeLT n (fun p => d (f p) (g p)) := by
  induction n generalizing i j f g with
  | zero =>
    rw [DegreeLT]
    intro p
    rcases show i = 0 ∨ j = 0 by omega with rfl|rfl
    · rw [DegreeLT] at h; simp [h]
    · rw [DegreeLT] at k; simp [k]
  | succ n ih =>
    cases i with
    | zero => rw [DegreeLT] at h; exact zero.congr (by simp [h])
    | succ i =>
    cases j with
    | zero => rw [DegreeLT] at k; exact zero.congr (by simp [k])
    | succ j =>
      rw [DegreeLT]
      intro l
      refine ((ih (h.diff l) (k.prepend l) (by omega)).add
        (ih h (k.diff l) (by omega))).congr fun p => ?_
      rw [map_sub, LinearMap.sub_apply, map_sub, sub_add_sub_cancel]

end DegreeLT

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.TruncatedPath
