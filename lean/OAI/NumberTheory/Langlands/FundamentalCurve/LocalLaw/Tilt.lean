module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.MaxConvex

/-!
# Tilting the cone of observables

For a triple of continuous functions, the slack is weighted expectation
at the endpoints minus expectation at the center. Given the integrated
comparison `MaxConvex`, the cone of maxima of (also deterministic affine)
observable combinations has nonnegative slack. We can enlarge this cone by
subtracting any element with zero slack: this still gives a cone closed
under maximum with nonnegative slack.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

/-- Relational form for observables. -/
abbrev Observables (X Y Z : Type) := (X → ℝ) → (Y → ℝ) → (Z → ℝ) → Prop

/-- Data for a convex-order comparison. -/
structure Comparison (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] where
  left : Mean X
  mid : Mean Y
  right : Mean Z
  t : ℝ
  obs : Observables X Y Z
  mem : t ∈ Set.Ioo 0 1
  ok : MaxConvex left.expect mid.expect right.expect t obs

namespace Comparison

variable {X Y Z : Type}

abbrev Triple (X Y Z : Type) := X ⊕ Y ⊕ Z → ℝ

abbrev l (f : Triple X Y Z) := fun x => f (.inl x)
abbrev m (f : Triple X Y Z) := fun y => f (.inr (.inl y))
abbrev r (f : Triple X Y Z) := fun z => f (.inr (.inr z))

abbrev triple (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ) : Triple X Y Z :=
  Sum.elim f (Sum.elim g h)

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (C : Comparison X Y Z) {f g : Triple X Y Z}

lemma continuous_l (cf : Continuous f) : Continuous (l f) := cf.comp continuous_inl
lemma continuous_m (cf : Continuous f) : Continuous (m f) :=
  cf.comp (continuous_inr.comp continuous_inl)
lemma continuous_r (cf : Continuous f) : Continuous (r f) :=
  cf.comp (continuous_inr.comp continuous_inr)

lemma continuous_triple {f : X → ℝ} {g : Y → ℝ} {h : Z → ℝ} (cf : Continuous f)
    (cg : Continuous g) (ch : Continuous h) : Continuous (triple f g h) :=
  cf.sumElim (cg.sumElim ch)

/-- Outcome slack. -/
def slack : Triple X Y Z →ₗ[ℝ] ℝ where
  toFun f := (1-C.t) * C.left.expect (l f) + C.t * C.right.expect (r f) -
    C.mid.expect (m f)
  map_add' := by
    intro f g
    unfold l m r
    simp only [Pi.add_apply, Mean.expect_add]
    ring
  map_smul' := by
    intro a f
    unfold l m r
    simp only [Pi.smul_apply, smul_eq_mul, Mean.expect_const_mul, RingHom.id_apply]
    ring

lemma slack_eq (f : Triple X Y Z) :
    C.slack f = (1-C.t) * C.left.expect (l f) + C.t * C.right.expect (r f) -
      C.mid.expect (m f) := rfl

/-- Continuous generators. -/
def Basic (f : Triple X Y Z) :=
  Continuous f ∧ ObsCone C.t C.obs (l f) (m f) (r f)

/-- Maxima of finitely many generators. -/
inductive Hull : Triple X Y Z → Prop
  | base {f : Triple X Y Z} (h : C.Basic f) : Hull f
  | join {f g : Triple X Y Z} : Hull f → Hull g → Hull (f ⊔ g)

/-- Enlarged cone. -/
def Tilt (f : Triple X Y Z) :=
  ∃ g, C.Hull g ∧ C.slack g = 0 ∧ C.Hull (f + g)

/-- Deterministic affine triple. -/
abbrev aff (a b : ℝ) : Triple X Y Z :=
  triple (fun _ => a) (fun _ => (1-C.t)*a + C.t*b) (fun _ => b)

lemma basic_aff (a b : ℝ) : C.Basic (C.aff a b) :=
  ⟨continuous_triple continuous_const continuous_const continuous_const, ObsCone.aff a b⟩

lemma slack_aff (a b : ℝ) : C.slack (C.aff a b) = 0 := by
  rw [slack_eq]
  unfold l m r
  simp [aff, triple]

lemma basic_const (a : ℝ) : C.Basic (fun _ => a) := by
  have h : (fun _ => a) = C.aff a a := by
    funext s
    rcases s with x|y|z
    · rfl
    · change a = _*a + _*a; ring
    · rfl
  rw [h]
  exact C.basic_aff ..

lemma hull_zero : C.Hull 0 := .base (C.basic_const 0)

variable {C}

lemma Basic.add (hf : C.Basic f) (hg : C.Basic g) : C.Basic (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma Hull.continuous (hf : C.Hull f) : Continuous f := by
  induction hf with
  | base h => exact h.1
  | join _ _ ih jh => exact ih.sup jh

lemma Hull.add (hf : C.Hull f) (hg : C.Hull g) : C.Hull (f+g) := by
  induction hf with
  | base h =>
    induction hg with
    | base k => exact .base (h.add k)
    | join _ _ i j => rw [add_sup]; exact i.join j
  | join _ _ i j => rw [sup_add]; exact i.join j

lemma Hull.smul (hf : C.Hull f) {a : ℝ} (ha : 0 ≤ a) : C.Hull (a • f) := by
  induction hf with
  | base h => exact .base ⟨h.1.const_smul a, .smul ha h.2⟩
  | @join f g _ _ i j =>
    have e : a • (f ⊔ g) = (a • f) ⊔ (a • g) :=
      funext fun _ => (show Monotone (a * ·) from
        fun _ _ h => mul_le_mul_of_nonneg_left h ha).map_sup _ _
    rw [e]; exact i.join j

open Finset in
private lemma Hull.rep (hf : C.Hull f) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (p : ι → Triple X Y Z),
      (∀ i, C.Basic (p i)) ∧ univ.sup' univ_nonempty p = f := by
  induction hf with
  | base h =>
    exact ⟨Unit, inferInstance, inferInstance, fun _ => _, fun _ => h, by simp⟩
  | join _ _ i j =>
    obtain ⟨ι,_,_,p,hp,rfl⟩ := i
    obtain ⟨κ,_,_,q,hq,rfl⟩ := j
    refine ⟨ι ⊕ κ, inferInstance, inferInstance, Sum.elim p q,
      (by rintro (i|j); exact hp _; exact hq _), ?_⟩
    apply eq_of_forall_ge_iff
    simp [sup'_le_iff]

open Finset in
lemma Hull.nonneg (hf : C.Hull f) : 0 ≤ C.slack f := by
  obtain ⟨ι,_,_,p,hp,rfl⟩ := hf.rep
  rw [slack_eq, sub_nonneg]
  have i := C.ok (fun i => l (p i)) (fun i => m (p i)) (fun i => r (p i)) (fun i => (hp i).2)
  have comm {S : Type} (a : S → X ⊕ Y ⊕ Z) :
      (univ.sup' univ_nonempty (fun i => fun x => p i (a x))) =
        fun x => (univ.sup' univ_nonempty p) (a x) := funext fun _ => by simp
  unfold l m r at i
  rw [comm (S := X), comm (S := Y), comm (S := Z)] at i
  exact i

lemma Hull.tilt (hf : C.Hull f) : C.Tilt f :=
  ⟨0, C.hull_zero, map_zero _, by rwa [add_zero]⟩

lemma Basic.tilt (hf : C.Basic f) : C.Tilt f := (Hull.base hf).tilt

lemma Tilt.continuous (hf : C.Tilt f) : Continuous f := by
  obtain ⟨g,hg,_,h⟩ := hf
  simpa using h.continuous.sub hg.continuous

lemma Tilt.nonneg (hf : C.Tilt f) : 0 ≤ C.slack f := by
  obtain ⟨g,_,e,h⟩ := hf
  simpa [e] using h.nonneg

lemma Tilt.neg (hf : C.Tilt f) (eq : C.slack f = 0) : C.Tilt (-f) := by
  obtain ⟨g,hg,e,h⟩ := hf
  exact ⟨_, h, by simp [eq, e], by simpa using hg⟩

lemma Tilt.add (hf : C.Tilt f) (hg : C.Tilt g) : C.Tilt (f+g) := by
  obtain ⟨_,h₁,e₁,f₁⟩ := hf
  obtain ⟨_,h₂,e₂,f₂⟩ := hg
  exact ⟨_, h₁.add h₂, by simp [e₁,e₂], by rw [add_add_add_comm]; exact f₁.add f₂⟩

lemma Tilt.smul (hf : C.Tilt f) {a : ℝ} (ha : 0 ≤ a) : C.Tilt (a • f) := by
  obtain ⟨_,h,e,i⟩ := hf
  exact ⟨_, h.smul ha, by simp [e], by rw [← smul_add]; exact i.smul ha⟩

lemma Tilt.join (hf : C.Tilt f) (hg : C.Tilt g) : C.Tilt (f ⊔ g) := by
  obtain ⟨u,h₁,e₁,f₁⟩ := hf
  obtain ⟨v,h₂,e₂,f₂⟩ := hg
  refine ⟨_, h₁.add h₂, by simp [e₁,e₂], ?_⟩
  rw [sup_add, ← add_assoc, add_comm u v, ← add_assoc]
  exact (f₁.add h₂).join (f₂.add h₁)

variable (C)

lemma tilt_zero : C.Tilt 0 := C.hull_zero.tilt
lemma tilt_const (a : ℝ) : C.Tilt (fun _ => a) := (C.basic_const a).tilt

end Comparison

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
