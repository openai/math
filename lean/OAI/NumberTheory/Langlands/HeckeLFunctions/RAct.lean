module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Right actions: bounded and precompact vectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

/-- Linear right action (of a discrete group). -/
structure RAct (G E : Type) [Group G] [NormedAddCommGroup E] [NormedSpace ℂ E] where
  run : G → E →L[ℂ] E
  start (x) : run 1 x = x
  step (g h x) : run (g*h) x = run h (run g x)

namespace RAct

open Set

section
variable {I X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Precompact range. -/
def Tight (f : I → X) := ∃ s, IsCompact s ∧ ∀ i, f i ∈ s

lemma Tight.map {f : I → X} (hf : Tight f) {p : X → Y} (hp : Continuous p) :
    Tight (fun i => p (f i)) :=
  let ⟨_,hs,h⟩ := hf
  ⟨_,hs.image hp,fun i => mem_image_of_mem p (h i)⟩

lemma Tight.pair {f : I → X} {g : I → Y} (hf : Tight f) (hg : Tight g) :
    Tight (fun i => (f i,g i)) :=
  let ⟨_,hs,h⟩ := hf
  let ⟨_,ht,k⟩ := hg
  ⟨_,hs.prod ht,fun i => ⟨h i,k i⟩⟩

lemma Tight.comp {J} {f : I → X} (hf : Tight f) (g : J → I) :
    Tight (fun j => f (g j)) :=
  let ⟨s,hs,h⟩ := hf
  ⟨s,hs,fun _ => h _⟩

lemma Tight.const (c : X) : Tight (fun _ : I => c) :=
  ⟨_,isCompact_singleton,fun _ => mem_singleton _⟩

lemma Tight.add [Add X] [ContinuousAdd X] {f g : I → X} (hf : Tight f) (hg : Tight g) :
    Tight (fun i => f i + g i) := (hf.pair hg).map continuous_add

lemma Tight.closure [T2Space X] {f : I → X} (hf : Tight f) :
    IsCompact (closure (range f)) := by
  obtain ⟨s,hs,h⟩ := hf
  exact hs.of_isClosed_subset isClosed_closure
    (closure_minimal (range_subset_iff.mpr h) hs.isClosed)
end

variable {I : Type}

def Bound {X : Type} [Norm X] (f : I → X) := ∃ c : ℝ, ∀ i, ‖f i‖ ≤ c

lemma Tight.bound {X : Type} [NormedAddCommGroup X] {f : I → X}
    (hf : Tight f) : Bound f := by
  obtain ⟨s,hs,h⟩ := hf
  obtain ⟨c,b⟩ := (hs.image continuous_norm).bddAbove
  exact ⟨c,fun i => b (mem_image_of_mem _ (h i))⟩

variable {G H : Type} [Group G] [Group H]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
lemma Bound.map {f : I → E} (hf : Bound f) (p : E →L[ℂ] F) :
    Bound (fun i => p (f i)) :=
  let ⟨c,h⟩ := hf
  ⟨‖p‖*c, fun i => (p.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))⟩

lemma Bound.apply {f : I → E} {p : I → E →L[ℂ] F}
    (hp : Bound p) (hf : Bound f) : Bound (fun i => p i (f i)) :=
  let ⟨c,h⟩ := hp
  let ⟨d,k⟩ := hf
  ⟨c*d,fun i => ((p i).le_opNorm _).trans
    (mul_le_mul (h i) (k i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))⟩

lemma uniform [CompleteSpace E] {p : I → E →L[ℂ] F}
    (h : ∀ x, Bound (fun i => p i x)) : Bound p :=
  banach_steinhaus h

instance : CoeFun (RAct G E) (fun _ => G → E →L[ℂ] E) := ⟨run⟩

variable (a : RAct G E)

/-- Bounded vectors. -/
def zone : Submodule ℂ E where
  carrier := {x | Bound (fun g => a g x)}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨c,h⟩ ⟨d,k⟩
    exact ⟨c+d,fun i => by simp only [map_add]; exact (norm_add_le ..).trans (add_le_add (h i) (k i))⟩
  smul_mem' := by
    rintro z x ⟨c,h⟩
    exact ⟨‖z‖*c, fun i => by simp only [map_smul,norm_smul]; gcongr; exact h _⟩

lemma mem_zone (x) : x ∈ a.zone ↔ Bound (fun g => a g x) := .rfl

lemma zone_closed_under (g) {x} (hx : x ∈ a.zone) : a g x ∈ a.zone := by
  obtain ⟨c,h⟩ := hx
  exact ⟨c,fun k => by simpa only [← a.step] using h (g*k)⟩

/-- Bounded part complemented, and has precompact orbits. -/
def Tame :=
  ∃ p : E →L[ℂ] E,
    (∀ x, Tight (fun g => a g (p x))) ∧
    ∀ x ∈ a.zone, p x = x

/-- Invariant functionals detected on bounded vectors. -/
def Spots :=
  ∀ f : E →L[ℂ] ℂ, (∀ g x, f (a g x) = f x) → (∀ x ∈ a.zone, f x = 0) →
    ∀ x, f x = 0

def res (q : H →* G) : RAct H E where
  run g := a (q g)
  start _ := by rw [map_one,a.start]
  step _ _ _ := by rw [map_mul,a.step]

def twist (χ : G →* ℂˣ) : RAct G E where
  run g := (χ g : ℂ) • a g
  start x := by simp [a.start]
  step g h x := by
    rw [smul_apply,smul_apply,smul_apply,map_mul,Units.val_mul,a.step,map_smul,mul_smul,smul_comm]

lemma twist_run (χ g x) : a.twist χ g x = (χ g:ℂ) • a g x := rfl

/-- Transfer along a finite-index homomorphism. -/
def Cover (q : H →* G) := ∃ s : Set G, s.Finite ∧ ∀ g, ∃ r ∈ s, ∃ h, g = q h * r

lemma of_cover {q : H →* G} (hq : Cover q) (ht : (a.res q).Tame) :
    a.Tame ∧ ((a.res q).Spots → a.Spots) := by
  obtain ⟨p,t,fix⟩ := ht
  obtain ⟨s,hs,hs'⟩ := hq
  have key (x) : Tight (fun g => a g (p x)) := by
    obtain ⟨u,hu,h⟩ := t x
    refine ⟨⋃ r ∈ s, a r '' u, hs.isCompact_biUnion fun r _ =>
      hu.image (a r).continuous, fun g => ?_⟩
    obtain ⟨r,hr,k,rfl⟩ := hs' g
    simp only [a.step]
    exact mem_biUnion hr (mem_image_of_mem _ (h k))
  refine ⟨⟨p,key,?_⟩,?_⟩
  · rintro x ⟨c,h⟩
    exact fix x ⟨c, fun _ => h _⟩
  · intro h f hf hf'
    refine h f (fun _ => hf _) fun x hx => ?_
    rw [← fix x hx]
    exact hf' _ (key x).bound

/-- An equivariant endomorphism whose range has precompact orbits modulo a character.
The character multiplies (normalizes) the original action. -/
structure Panel (χ : G →* ℂˣ) (s : E →L[ℂ] E) : Prop where
  comm (g x) : a g (s x) = s (a g x)
  tight (x) : Tight (fun g => a.twist χ g (s x))

/-- Identity is a sum of panels. -/
def Wood :=
  ∀ P : (E →L[ℂ] E) → Prop, (∀ χ s, a.Panel χ s → P s) →
    (∀ s t, P s → P t → P (s+t)) → P (.id _ _)

/-- Stable subspace. -/
def Stable (u : Submodule ℂ E) :=
  ∀ g, ∀ x ∈ u, a g x ∈ u

/-- Semisimple in the ordinary sense: every subrep has a complementary subrep. -/
def Semisimple :=
  ∀ u, a.Stable u → ∃ v, a.Stable v ∧ IsCompl u v

end RAct
end OAI.NumberTheory.Langlands.HeckeLFunctions
