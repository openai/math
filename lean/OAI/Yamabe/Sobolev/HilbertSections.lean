module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach

namespace OAI

/-!
# Hilbert spaces of sections

Shared by the local Fourier sequence spaces and the global Sobolev spaces. The user provides
a membership predicate on E-valued functions. The only data needed are that the predicate is
representable as the image of a Hilbert space by a pointwise continuous linear map. This
determines a Hilbert topology on the space of such functions.

- `OAI.Yamabe.Sobolev.HilbertSections p`: subtype for the predicate `p`
- `[Yamabe.Sobolev.HasHilbertTopology p]`: induces the Hilbert instances
- `Yamabe.Sobolev.HasHilbertTopology.of_range`: constructor from an image
- `Yamabe.Sobolev.HilbertSections.eval`: continuous linear evaluation
- `Yamabe.Sobolev.HilbertSections.lift`: closed graph lifting into the space

Definitional guarantees: pointwise linear operations and projection (`.val` is also CoeFun).
No guarantees about the norm; it is only canonical up to equivalence.
-/

public noncomputable section

namespace Yamabe.Sobolev

variable {X E : Type*}

/-- Subtype wrapper with its own topology. -/
structure HilbertSections (p : (X → E) → Prop) where
  val : X → E
  property : p val

namespace HilbertSections
variable {p : (X → E) → Prop}

instance : CoeFun (HilbertSections p) (fun _ => X → E) := ⟨val⟩

lemma val_injective : Function.Injective (@val _ _ p) :=
  fun | ⟨_,_⟩, ⟨_,_⟩, rfl => rfl

@[ext]
lemma ext {f g : HilbertSections p} (h : ∀ x, f x = g x) : f = g := val_injective (funext h)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

class Linear (p : (X → E) → Prop) : Prop where
  zero : p 0
  add : ∀ {f g}, p f → p g → p (f + g)
  smul : ∀ {f} (r : ℝ), p f → p (r • f)

@[expose] def submodule (p : (X → E) → Prop) [Linear p] : Submodule ℝ (X → E) where
  carrier := {f | p f}
  zero_mem' := Linear.zero (p := p)
  add_mem' := Linear.add (p := p)
  smul_mem' r _ := Linear.smul (p := p) r

variable [Linear p]

instance : Zero (HilbertSections p) := ⟨⟨0, Linear.zero⟩⟩
instance : Add (HilbertSections p) := ⟨fun f g => ⟨f.val + g.val, Linear.add f.property g.property⟩⟩
instance : Neg (HilbertSections p) := ⟨fun f => ⟨-f.val, (submodule p).neg_mem f.property⟩⟩
instance : Sub (HilbertSections p) :=
  ⟨fun f g => ⟨f.val - g.val, (submodule p).sub_mem f.property g.property⟩⟩
instance : SMul ℕ (HilbertSections p) :=
  ⟨fun n f => ⟨n • f.val, (submodule p).nsmul_mem f.property n⟩⟩
instance : SMul ℤ (HilbertSections p) :=
  ⟨fun n f => ⟨n • f.val, (submodule p).toAddSubgroup.zsmul_mem f.property n⟩⟩
instance : SMul ℝ (HilbertSections p) := ⟨fun r f => ⟨r • f.val, Linear.smul r f.property⟩⟩

@[simp] lemma val_zero : (0 : HilbertSections p).val = 0 := rfl
@[simp] lemma val_add (f g : HilbertSections p) : (f+g).val = f.val + g.val := rfl
@[simp] lemma val_neg (f : HilbertSections p) : (-f).val = -f.val := rfl
@[simp] lemma val_sub (f g : HilbertSections p) : (f-g).val = f.val - g.val := rfl
@[simp] lemma val_smul (r : ℝ) (f : HilbertSections p) : (r • f).val = r • f.val := rfl

instance : AddCommGroup (HilbertSections p) := fast_instance%
  val_injective.addCommGroup val val_zero val_add val_neg val_sub (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (HilbertSections p) := fast_instance%
  Function.Injective.module ℝ ⟨⟨val, val_zero⟩, val_add⟩ val_injective val_smul

end HilbertSections

/-- Hilbertizable function space predicate. Use `HasHilbertTopology.of_range`. -/
class HasHilbertTopology [NormedAddCommGroup E] [NormedSpace ℝ E] (p : (X → E) → Prop) : Prop
    extends HilbertSections.Linear p where
  witness : ∃ c : InnerProductSpace.Core ℝ (HilbertSections p),
    letI := c.toNormedAddCommGroup
    CompleteSpace (HilbertSections p) ∧ ∀ x, Continuous fun f : HilbertSections p => f x

namespace HilbertSections
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {p : (X → E) → Prop} [HasHilbertTopology p]

@[implicit_reducible] def core (p : (X → E) → Prop) [HasHilbertTopology p] : InnerProductSpace.Core ℝ (HilbertSections p) :=
  (HasHilbertTopology.witness (p := p)).choose

@[implicit_reducible]
def modelNorm : NormedAddCommGroup (HilbertSections p) := (core p).toNormedAddCommGroup

instance : NormedAddCommGroup (HilbertSections p) where
  toNorm := modelNorm.toNorm
  toMetricSpace := modelNorm.toMetricSpace
  toAddCommGroup := inferInstance
  dist_eq := by exact modelNorm.dist_eq

@[implicit_reducible]
def modelInner : InnerProductSpace ℝ (HilbertSections p) :=
  InnerProductSpace.ofCore (core p).toCore

instance : NormedSpace ℝ (HilbertSections p) where
  toModule := inferInstance
  norm_smul_le := by exact modelInner.norm_smul_le

instance : InnerProductSpace ℝ (HilbertSections p) where
  toInner := modelInner.toInner
  toNormedSpace := inferInstance
  norm_sq_eq_re_inner := by exact modelInner.norm_sq_eq_re_inner
  conj_inner_symm := by exact modelInner.conj_inner_symm
  add_left := by exact modelInner.add_left
  smul_left := by exact modelInner.smul_left

instance : CompleteSpace (HilbertSections p) := (HasHilbertTopology.witness (p := p)).choose_spec.1

/-- Evaluation as a continuous linear map. -/
@[expose]
def eval (x : X) : HilbertSections p →L[ℝ] E where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by exact (HasHilbertTopology.witness (p := p)).choose_spec.2 x

@[simp] lemma eval_apply (x : X) (f : HilbertSections p) : eval x f = f x := rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

lemma continuous_of_eval (f : P →ₗ[ℝ] HilbertSections p)
    (h : ∀ x : X, Continuous fun a => f a x) : Continuous f := by
  apply f.continuous_of_isClosed_graph
  have eq : (f.graph : Set (P × HilbertSections p)) =
      ⋂ x, {a | f a.1 x = a.2 x} := by
    ext a
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_graph_iff]
    exact ⟨fun ha x => congrArg (fun u : HilbertSections p => u x) ha.symm, fun ha => (ext ha).symm⟩
  rw [eq]
  exact isClosed_iInter fun x =>
    isClosed_eq ((h x).comp continuous_fst) ((eval x).continuous.comp continuous_snd)

/-- Assemble from pointwise continuous linear maps. -/
@[expose]
def lift (ev : X → P →L[ℝ] E) (h : ∀ a, p fun x => ev x a) : P →L[ℝ] HilbertSections p :=
 let f : P →ₗ[ℝ] HilbertSections p := {
  toFun a := ⟨_, h a⟩
  map_add' _ _ := ext fun x => (ev x).map_add _ _
  map_smul' _ _ := ext fun x => (ev x).map_smul _ _
 }
 ⟨f, continuous_of_eval f fun x => (ev x).continuous⟩

@[simp] lemma lift_apply (ev : X → P →L[ℝ] E) (h : ∀ a, p fun x => ev x a)
    (a : P) (x : X) :
    lift ev h a x = ev x a := rfl

@[expose] def inclusion {q : (X → E) → Prop} [HasHilbertTopology q] (h : ∀ f, p f → q f) :
    HilbertSections p →L[ℝ] HilbertSections q :=
  lift eval fun f => h _ f.property

@[simp] lemma inclusion_val {q : (X → E) → Prop} [HasHilbertTopology q] (h : ∀ f, p f → q f)
    (f : HilbertSections p) :
    (inclusion h f).val = f.val := rfl

end HilbertSections

namespace HasHilbertTopology

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {p : (X → E) → Prop}
variable (P : Type*) [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

private lemma of_bij [HilbertSections.Linear p] (e : HilbertSections p ≃ₗ[ℝ] P)
    (h : ∀ x : X, Continuous fun a : P => (e.symm a) x) :
    HasHilbertTopology p := by
  let c : InnerProductSpace.Core ℝ (HilbertSections p) := {
    inner a b := inner ℝ (e a) (e b)
    conj_inner_symm _ _ := inner_conj_symm _ _
    re_inner_nonneg _ := inner_self_nonneg
    add_left x y z := by change inner ℝ (e (x+y)) _ = _; rw [map_add]; exact inner_add_left _ _ _
    smul_left x y a := by
      change inner ℝ (e (a • x)) _ = _
      rw [map_smul]
      exact inner_smul_left _ _ _
    definite a ha := e.injective ((inner_self_eq_zero.mp ha).trans (map_zero _).symm)
  }
  let := c.toNormedAddCommGroup
  let i : HilbertSections p ≃ₗᵢ[ℝ] P := {
    e with
    norm_map' := fun a => by
      change ‖e a‖ = Real.sqrt (inner ℝ (e a) (e a))
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  }
  refine { witness := ⟨c, i.toIsometryEquiv.completeSpace, fun x => ?_⟩ }
  convert (h x).comp i.continuous using 1
  funext a
  simp only [Function.comp_apply, i, LinearIsometryEquiv.coe_mk, LinearEquiv.symm_apply_apply]

private lemma bij_perp {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [CompleteSpace P] {Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (f : P →ₗ[ℝ] Q) (hf : Function.Surjective f)
    (hker : IsClosed (f.ker : Set P)) :
    Function.Bijective (f.domRestrict (f.ker)ᗮ) := by
  have : CompleteSpace f.ker := hker.completeSpace_coe
  have hc := f.ker.isCompl_orthogonal
  constructor
  · intro x y h
    have hk : x.val - y.val ∈ f.ker := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact h
    have hboth : x.val - y.val ∈ f.ker ⊓ f.kerᗮ :=
      ⟨hk, f.kerᗮ.sub_mem x.property y.property⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hboth
    exact Subtype.ext hboth
  · intro y
    obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ f.ker ⊔ f.kerᗮ := by rw [hc.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨b, hb⟩, ?_⟩
    rw [map_add, LinearMap.mem_ker.mp ha, zero_add]
    rfl

lemma of_range (ev : X → P →L[ℝ] E)
    (hp : ∀ f, p f ↔ ∃ a, ∀ x, ev x a = f x) :
    HasHilbertTopology p := by
  have : HilbertSections.Linear p :=
    { zero := (hp _).mpr ⟨0, fun _ => map_zero _⟩
      add := by
        intro f g hf hg
        obtain ⟨a, ha⟩ := (hp _).mp hf
        obtain ⟨b, hb⟩ := (hp _).mp hg
        exact (hp _).mpr ⟨a+b, fun x => by rw [map_add, ha, hb]; rfl⟩
      smul := by
        intro f r hf
        obtain ⟨a, ha⟩ := (hp _).mp hf
        exact (hp _).mpr ⟨r • a, fun x => by rw [map_smul, ha]; rfl⟩ }
  let f : P →ₗ[ℝ] HilbertSections p := {
    toFun a := ⟨fun x => ev x a, (hp _).mpr ⟨a, fun _ => rfl⟩⟩
    map_add' _ _ := HilbertSections.ext fun x => (ev x).map_add _ _
    map_smul' _ _ := HilbertSections.ext fun x => (ev x).map_smul _ _
  }
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨a, ha⟩ := (hp _).mp g.property
    exact ⟨a, HilbertSections.ext ha⟩
  have hk : IsClosed (f.ker : Set P) := by
    convert isClosed_iInter fun x => isClosed_eq (ev x).continuous
      (continuous_const (y := (0 : E)))
    ext a
    rw [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_iInter]
    exact ⟨fun h x => congrArg (fun u : HilbertSections p => u x) h, fun h => HilbertSections.ext h⟩
  exact of_bij _ (LinearEquiv.ofBijective _ (bij_perp f hf hk)).symm
    fun x => (ev x).continuous.comp continuous_subtype_val

lemma of_pi {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [CompleteSpace P] {ι : Type*} [Fintype ι]
    (ev : X → (ι → P) →L[ℝ] E)
    (hp : ∀ f, p f ↔ ∃ a, ∀ x, ev x a = f x) :
    HasHilbertTopology p := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => P)
  exact of_range _ (fun x => (ev x).comp e.toContinuousLinearMap)
    fun f => (hp f).trans e.surjective.exists

end HasHilbertTopology

lemma split_hilbert {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : P →L[ℝ] E) (hf : Function.Surjective f) :
    ∃ g : E →L[ℝ] P, Function.RightInverse g f := by
  let K := f.toLinearMap.kerᗮ
  let u := f.comp K.subtypeL
  have hu : Function.Bijective u :=
    HasHilbertTopology.bij_perp f.toLinearMap hf (f.isClosed_ker)
  let e := ContinuousLinearEquiv.ofBijective u
    (LinearMap.ker_eq_bot.mpr hu.1) (LinearMap.range_eq_top.mpr hu.2)
  exact ⟨K.subtypeL.comp e.symm.toContinuousLinearMap, e.apply_symm_apply⟩

lemma split_hilbert_pi {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} [Fintype ι]
    (f : (ι → P) →L[ℝ] E) (hf : Function.Surjective f) :
    ∃ g : E →L[ℝ] (ι → P), Function.RightInverse g f := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => P)
  obtain ⟨g, hg⟩ := split_hilbert (f.comp e.toContinuousLinearMap) (hf.comp e.surjective)
  exact ⟨e.toContinuousLinearMap.comp g, hg⟩

end Yamabe.Sobolev

end

end OAI
