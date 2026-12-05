module

public import OAI.Yamabe.Manifolds.FilterLimit.Space
public import OAI.Yamabe.Uhlenbeck.CovariantJets
public import OAI.Yamabe.Uhlenbeck.LpDefs
public import OAI.Yamabe.Manifolds.SmoothGroupHom.Representation
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
import OAI.Yamabe.Uhlenbeck.GaugeCalculus
import OAI.Yamabe.Uhlenbeck.GaugeCommutators
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative

namespace OAI

/-!
# Weighted expressions

 The constructor rules are the primary
means of proving `PolynomialOrder`. They express that a family of fields (in a given
representation) is a controlled polynomial in covariant derivatives of
the basic curvature-like variable w; coefficients depend on space, family
index and a bounded variable q. Such fields form a filtered algebra under
tensor operations; covariant derivative has filtration shift +1.
The bootstrap uses a stronger zero-shift rule specific to applying a Dirac
operator to a pure jet of w.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.Uhlenbeck.Estimates
open Yamabe.Manifolds Yamabe.Uhlenbeck.RadialGauge Filter Set MeasureTheory
open scoped ENNReal Yamabe.NormedInstances

/-- Background data for one use of the bootstrap. -/
structure BootstrapData (ι G Q W : Type) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] where
  filter : Filter ι
  punctured : Bool
  radius : ℝ
  bundle : ι → Bundle E4 G
  connection : ι → Connection E4 G
  representation : G →G (Q ≃L[ℝ] Q)
  symbol : G →G (W ≃L[ℝ] W)
  q : ι → E4 → Q
  w : ι → E4 → W

namespace BootstrapData

variable {ι G Q W : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [FiniteDimensional ℝ (Lie G)]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable (b : BootstrapData ι G Q W)

/-- Full spatial domain (open set). -/
abbrev dom : Set E4 := region b.punctured b.radius

/-- Geometric smoothness on the domain in the tail of the family. -/
def EventuallySmooth : Prop := ∀ᶠ i in b.filter,
  RegularConnection (b.bundle i) (b.connection i) b.dom ∧
  SmoothSection (b.bundle i) b.representation (b.q i) b.dom ∧
  SmoothSection (b.bundle i) b.symbol (b.w i) b.dom

/-- Interior uniform boundedness of q. -/
def FieldBounded : Prop := ∀ s : ℝ, 0 < s → s < b.radius →
  ∃ C : ℝ, ∀ᶠ i in b.filter, ∀ x ∈ region b.punctured s, ‖b.q i x‖ ≤ C

/-- Coefficient regularity on the cloud and equivariance in q. -/
structure Coeff {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (τ : G →G (T ≃L[ℝ] T)) (F : FilterLimit b.filter × E4 × Q → T) : Prop where
  lim : ∀ x : E4, ‖x‖ < b.radius → ∀ y : Q, SmoothAt ⊤ F (.limitPoint, x, y)
  ev : ∀ᶠ i in b.filter, ∀ x ∈ b.dom, ∀ y : Q,
    SmoothAt ⊤ F (.at i, x, y) ∧ ∀ g : G, F (.at i, x, b.representation g y) = τ g (F (.at i, x, y))

/-- Pure jet of w in coordinate basis. -/
def covariantJetFamily (L : List (Fin 4)) : ι → E4 → W :=
  fun i => covariantJet (b.bundle i) (b.connection i) b.symbol L (b.w i)

/-- A field belongs to filtration level n. -/
inductive PolynomialOrder : ∀ {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T],
    (G →G (T ≃L[ℝ] T)) → ℕ → (ι → E4 → T) → Prop
  | coeff {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      {τ : G →G (T ≃L[ℝ] T)} {F : FilterLimit b.filter × E4 × Q → T}
      (h : b.Coeff τ F) :
      PolynomialOrder τ 0 (fun i x => F (.at i, x, b.q i x))
  | covariantJetFamily (L : List (Fin 4)) :
      PolynomialOrder b.symbol (L.length + 1) (b.covariantJetFamily L)
  | mono {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      {τ : G →G (T ≃L[ℝ] T)} {n m : ℕ} {f : ι → E4 → T}
      (h : PolynomialOrder τ n f) (hnm : n ≤ m) :
      PolynomialOrder τ m f
  | congr {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      {τ : G →G (T ≃L[ℝ] T)} {n : ℕ} {f f' : ι → E4 → T}
      (h : PolynomialOrder τ n f) (he : ∀ᶠ i in b.filter, ∀ x ∈ b.dom, f i x = f' i x) :
      PolynomialOrder τ n f'
  | add {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      {τ : G →G (T ≃L[ℝ] T)} {n : ℕ} {f f' : ι → E4 → T}
      (h : PolynomialOrder τ n f) (h' : PolynomialOrder τ n f') :
      PolynomialOrder τ n (fun i x => f i x + f' i x)
  | lin {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
      {τ : G →G (T ≃L[ℝ] T)} {n : ℕ} {f : ι → E4 → T}
      (h : PolynomialOrder τ n f)
      (υ : G →G (U ≃L[ℝ] U)) (A : T →L[ℝ] U)
      (he : ∀ g : G, ∀ x : T, A (τ g x) = υ g (A x)) :
      PolynomialOrder υ n (fun i x => A (f i x))
  | bil {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
      {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
      {τ : G →G (T ≃L[ℝ] T)} {υ : G →G (U ≃L[ℝ] U)}
      {n m : ℕ} {f : ι → E4 → T} {f' : ι → E4 → U}
      (h : PolynomialOrder τ n f) (h' : PolynomialOrder υ m f')
      (ψ : G →G (S ≃L[ℝ] S)) (B : T →L[ℝ] U →L[ℝ] S)
      (he : ∀ g : G, ∀ x y, B (τ g x) (υ g y) = ψ g (B x y)) :
      PolynomialOrder ψ (n + m) (fun i x => B (f i x) (f' i x))

/-- Weight-one control of the first covariant derivative of q. -/
def PolynomialGradient : Prop :=
  ∀ j, b.PolynomialOrder b.representation 1 (fun i => dv (b.bundle i) (b.connection i) b.representation j (b.q i))

variable {b}
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {τ : G →G (T ≃L[ℝ] T)}
  {n m : ℕ} {f g : ι → E4 → T}

/-!
## Algebraic operations on weighted fields
-/

omit [FiniteDimensional ℝ (Lie G)] in
lemma poly_q (b : BootstrapData ι G Q W) : b.PolynomialOrder b.representation 0 b.q := by
  refine PolynomialOrder.coeff (F := fun z => z.2.2) ?_
  exact ⟨fun _ _ _ => smoothAt_id.snd.snd,
    .of_forall fun _ _ _ _ => ⟨smoothAt_id.snd.snd, fun _ => rfl⟩⟩

omit [FiniteDimensional ℝ (Lie G)] in
lemma poly_w (b : BootstrapData ι G Q W) : b.PolynomialOrder b.symbol 1 b.w :=
  PolynomialOrder.covariantJetFamily []

namespace PolynomialOrder

section

omit [FiniteDimensional ℝ (Lie G)]

lemma const (v : T) (he : ∀ g, τ g v = v) :
    b.PolynomialOrder τ 0 (fun _ _ => v) := by
  refine coeff (F := fun _ => v) ?_
  exact ⟨fun _ _ _ => smoothAt_const,
    .of_forall fun _ _ _ _ => ⟨smoothAt_const, fun g => (he g).symm⟩⟩

lemma zero : b.PolynomialOrder τ n (fun _ _ => 0) :=
  (const 0 (fun _ => map_zero _)).mono (Nat.zero_le _)

lemma neg (h : b.PolynomialOrder τ n f) : b.PolynomialOrder τ n (fun i x => -f i x) :=
  h.lin τ (-ContinuousLinearMap.id ℝ T) <| fun g v => (map_neg (τ g) v).symm

lemma sub (h : b.PolynomialOrder τ n f) (h' : b.PolynomialOrder τ n g) :
    b.PolynomialOrder τ n (fun i x => f i x - g i x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma sum {α : Type*} {s : Finset α} {f : α → ι → E4 → T}
    (h : ∀ j ∈ s, b.PolynomialOrder τ n (f j)) :
    b.PolynomialOrder τ n (fun i x => ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma sum_all {α : Type*} [Fintype α] {f : α → ι → E4 → T}
    (h : ∀ j, b.PolynomialOrder τ n (f j)) :
    b.PolynomialOrder τ n (fun i x => ∑ j, f j i x) :=
  sum fun j _ => h j

lemma smul {a : ι → E4 → ℝ} (ha : b.PolynomialOrder (SmoothGroupHom.trivialGL G ℝ) n a)
    (h : b.PolynomialOrder τ m f) :
    b.PolynomialOrder τ (n + m) (fun i x => a i x • f i x) :=
  ha.bil h τ (ContinuousLinearMap.lsmul ℝ ℝ) fun g x y => (map_smul (τ g) x y).symm

lemma smul0 {a : ι → E4 → ℝ} (ha : b.PolynomialOrder (SmoothGroupHom.trivialGL G ℝ) 0 a)
    (h : b.PolynomialOrder τ n f) :
    b.PolynomialOrder τ n (fun i x => a i x • f i x) := by
  simpa only [Nat.zero_add] using ha.smul h

lemma coeff_base {F : FilterLimit b.filter × E4 → T}
    (hlim : ∀ x : E4, ‖x‖ < b.radius → SmoothAt ⊤ F (.limitPoint, x))
    (hev : ∀ᶠ i in b.filter, ∀ x ∈ b.dom, SmoothAt ⊤ F (.at i, x)) :
    b.PolynomialOrder (SmoothGroupHom.trivialGL G T) 0 (fun i x => F (.at i, x)) := by
  refine coeff (F := fun z => F (z.1, z.2.1)) ?_
  constructor
  · exact fun x hx _ => (hlim x hx).comp_of_eq (smoothAt_id.fst.prodMk smoothAt_id.snd.fst) rfl
  · exact hev.mono fun i hi x hx _ =>
      ⟨(hi x hx).comp_of_eq (smoothAt_id.fst.prodMk smoothAt_id.snd.fst) rfl, fun _ => rfl⟩

end

end PolynomialOrder

/-- A cloud coefficient that only depends on the base point, not on q. -/
structure SmoothCoefficient (b : BootstrapData ι G Q W) (X : FilterLimit b.filter × E4 → T) :
    Prop where
  smooth_limit : ∀ x : E4, ‖x‖ < b.radius → SmoothAt ⊤ X (.limitPoint, x)
  eventually_smooth : ∀ᶠ i in b.filter, ∀ x ∈ b.dom, SmoothAt ⊤ X (.at i, x)

namespace SmoothCoefficient

variable {X : FilterLimit b.filter × E4 → T}

omit [FiniteDimensional ℝ (Lie G)] [FiniteDimensional ℝ T] in
lemma const (v : T) : b.SmoothCoefficient (fun _ => v) :=
  ⟨fun _ _ => smoothAt_const, .of_forall fun _ _ _ => smoothAt_const⟩

omit [FiniteDimensional ℝ (Lie G)] in
lemma field (h : b.SmoothCoefficient X) :
    b.PolynomialOrder (SmoothGroupHom.trivialGL G T) 0 (fun i x => X (.at i, x)) :=
  .coeff_base h.smooth_limit h.eventually_smooth

omit [FiniteDimensional ℝ (Lie G)] [FiniteDimensional ℝ T] in
lemma fderiv_base (h : b.SmoothCoefficient X) :
    b.SmoothCoefficient (fun z => fderiv ℝ (fun x => X (z.1, x)) z.2) :=
  ⟨fun x hx => (h.smooth_limit x hx).fderiv_right le_top,
    h.eventually_smooth.mono fun _ hi x hx => (hi x hx).fderiv_right le_top⟩

omit [FiniteDimensional ℝ (Lie G)] in
lemma fderiv_poly (h : b.SmoothCoefficient X) :
    b.PolynomialOrder (SmoothGroupHom.trivialGL G (E4 →L[ℝ] T)) 0
      (fun i => fderiv ℝ (fun x => X (.at i, x))) :=
  h.fderiv_base.field

omit [FiniteDimensional ℝ (Lie G)] [FiniteDimensional ℝ T] in
lemma contDiffOn (h : b.SmoothCoefficient X) :
    ∀ᶠ i in b.filter, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => X (.at i, x)) b.dom := by
  refine h.eventually_smooth.mono fun i hi x hx => ?_
  have sa : SmoothAt ⊤ (fun x => X (.at i, x)) x :=
    (hi x hx).comp (smoothAt_const.prodMk smoothAt_id)
  exact sa.contDiffAt.contDiffWithinAt

end SmoothCoefficient

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {υ : G →G (U ≃L[ℝ] U)}

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.prodMk {g : ι → E4 → U} (h : b.PolynomialOrder τ n f)
    (h' : b.PolynomialOrder υ n g) :
    b.PolynomialOrder (τ.prodGL υ) n (fun i x => (f i x, g i x)) := by
  have hl := h.lin (τ.prodGL υ) (ContinuousLinearMap.inl ℝ T U)
    (fun j _ => Prod.ext rfl (map_zero (υ j)).symm)
  have hr := h'.lin (τ.prodGL υ) (ContinuousLinearMap.inr ℝ T U)
    (fun j _ => Prod.ext (map_zero (τ j)).symm rfl)
  exact (hl.add hr).congr (.of_forall fun i x _ =>
    Prod.ext (add_zero (f i x)) (zero_add (g i x)))

omit [LieGroup G] [FiniteDimensional ℝ (Lie G)] [FiniteDimensional ℝ T] [FiniteDimensional ℝ U] in
lemma arrow_apply (τ : G →G (T ≃L[ℝ] T)) (υ : G →G (U ≃L[ℝ] U))
    (j : G) (A : T →L[ℝ] U) (y : T) :
    (τ.arrowGL υ j A) (τ j y) = υ j (A y) := by
  change υ j (A ((τ j).symm (τ j y))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

omit [LieGroup G] [FiniteDimensional ℝ (Lie G)] [FiniteDimensional ℝ T] [FiniteDimensional ℝ U] in
lemma arrow_ext {j : G} {A B : T →L[ℝ] U}
    (h : ∀ y, B (τ j y) = υ j (A y)) : B = τ.arrowGL υ j A := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (τ j).surjective y
  rw [h, arrow_apply]

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.clm_apply {A : ι → E4 → T →L[ℝ] U}
    (h : b.PolynomialOrder (τ.arrowGL υ) n A) (hf : b.PolynomialOrder τ m f) :
    b.PolynomialOrder υ (n + m) (fun i x => A i x (f i x)) :=
  h.bil hf υ (ContinuousLinearMap.id ℝ (T →L[ℝ] U)) (arrow_apply τ υ)

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.clm_apply_trivial {A : ι → E4 → T →L[ℝ] U}
    (h : b.PolynomialOrder (SmoothGroupHom.trivialGL G (T →L[ℝ] U)) n A)
    (hf : b.PolynomialOrder (SmoothGroupHom.trivialGL G T) m f) :
    b.PolynomialOrder (SmoothGroupHom.trivialGL G U) (n + m) (fun i x => A i x (f i x)) :=
  h.bil hf (SmoothGroupHom.trivialGL G U) (ContinuousLinearMap.id ℝ (T →L[ℝ] U))
    (fun _ _ _ => rfl)

lemma alt2_expand {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Alternating E V 2) (v : Fin 4 → E) (c d : Fin 4 → ℝ) :
    a ![∑ j, c j • v j, ∑ k, d k • v k] = ∑ j, c j • ∑ k, d k • a ![v j, v k] := by
  let A := a.toContinuousMultilinearMap
  have fst (x y : E) : (A.toContinuousLinearMap ![0, y] 0) x = a ![x, y] := by
    rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
    apply congrArg A
    funext j; fin_cases j <;> rfl
  have snd (x y : E) : (A.toContinuousLinearMap ![x, 0] 1) y = a ![x, y] := by
    rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
    apply congrArg A
    funext j; fin_cases j <;> rfl
  rw [← fst, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, fst, ← snd, map_sum]
  simp only [map_smul]
  simp only [snd]

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.alt_expand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → E4 → Alternating E T 2) (v : Fin 4 → ι → E4 → E)
    (hav : ∀ j k, b.PolynomialOrder τ n (fun i x => a i x ![v j i x, v k i x]))
    {X Y : ι → E4 → E} {c d : Fin 4 → ι → E4 → ℝ}
    (hc : ∀ j, b.PolynomialOrder (SmoothGroupHom.trivialGL G ℝ) 0 (c j))
    (hd : ∀ j, b.PolynomialOrder (SmoothGroupHom.trivialGL G ℝ) 0 (d j))
    (hX : ∀ᶠ i in b.filter, ∀ x ∈ b.dom, ∑ j, c j i x • v j i x = X i x)
    (hY : ∀ᶠ i in b.filter, ∀ x ∈ b.dom, ∑ j, d j i x • v j i x = Y i x) :
    b.PolynomialOrder τ n (fun i x => a i x ![X i x, Y i x]) := by
  have h := PolynomialOrder.sum_all fun j => (hc j).smul0
    (PolynomialOrder.sum_all fun k => (hd k).smul0 (hav j k))
  refine h.congr ((hX.and hY).mono fun i hi x hx => ?_)
  rw [← hi.1 x hx, ← hi.2 x hx]
  exact (alt2_expand (a i x) (v · i x) (c · i x) (d · i x)).symm

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.coord {X : ι → E4 → E4}
    (h : b.PolynomialOrder (SmoothGroupHom.trivialGL G E4) n X)
    (j : Fin 4) :
    b.PolynomialOrder (SmoothGroupHom.trivialGL G ℝ) n (fun i x => X i x j) :=
  h.lin (SmoothGroupHom.trivialGL G ℝ) (E4.proj j) (fun _ _ => rfl)

/-!
## Covariant derivative raises weight by at most one

The grad q hypothesis is just that a particular field of weight zero
differentiates into weight ≤ 1. The chain rule then handles all fields
of the form F(...,q) built from any coefficient F; its Jacobian is itself
a coefficient for the natural Hom representation. All other cases use
standard product rules. We have to check intrinsic smoothness separately,
which does not require grad q.
-/

omit [FiniteDimensional ℝ (Lie G)] in
lemma dom_open (b : BootstrapData ι G Q W) : IsOpen b.dom :=
  isOpen_region ..

namespace Coeff

variable {F : FilterLimit b.filter × E4 × Q → T}

omit [FiniteDimensional ℝ (Lie G)] in
lemma ev_slice (h : b.Coeff τ F) :
    ∀ᶠ i in b.filter,
      (∀ x ∈ b.dom, ∀ y, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => F (.at i, z)) (x, y)) ∧
      (∀ x ∈ b.dom, ∀ g y, F (.at i, x, b.representation g y) = τ g (F (.at i, x, y))) := by
  refine h.ev.mono fun i hi => ⟨fun x hx y => ?_, fun x hx g y => (hi x hx y).2 g⟩
  have sa : SmoothAt ⊤ (fun z => F (.at i, z)) (x, y) :=
    (hi x hx y).1.comp (smoothAt_const.prodMk smoothAt_id)
  exact sa.contDiffAt

omit [FiniteDimensional ℝ (Lie G)] in
lemma fderiv_coeff (h : b.Coeff τ F) :
    b.Coeff (((SmoothGroupHom.trivialGL G E4).prodGL b.representation).arrowGL τ)
      (fun z => fderiv ℝ (fun t => F (z.1, t)) z.2) := by
  constructor
  · exact fun x hx y => (h.lim x hx y).fderiv_right le_top
  · filter_upwards [h.ev, h.ev_slice] with i hi hs x hx y
    refine ⟨(hi x hx y).1.fderiv_right le_top, fun g => arrow_ext fun v => ?_⟩
    exact fderiv_equiv b.dom_open b.representation τ (fun z => F (.at i, z)) hs.1 hs.2 hx g y v.1 v.2

omit [FiniteDimensional ℝ (Lie G)] in
lemma dv_poly (h : b.Coeff τ F) (hv : b.EventuallySmooth) (hq : b.PolynomialGradient) (j : Fin 4) :
    b.PolynomialOrder τ 1 (fun i => RadialGauge.dv (b.bundle i) (b.connection i) τ j (fun x => F (.at i, x, b.q i x))) := by
  have he : b.PolynomialOrder (SmoothGroupHom.trivialGL G E4) 1 (fun _ _ => E4.basis j) :=
    (PolynomialOrder.const _ (fun _ => rfl)).mono (Nat.zero_le _)
  refine ((PolynomialOrder.coeff h.fderiv_coeff).clm_apply (he.prodMk (hq j))).congr ?_
  filter_upwards [hv, h.ev_slice] with i hi hs x hx
  exact (covariantDeriv_comp hi.1 hi.2.1 τ (fun z => F (.at i, z)) hs.1 hs.2 hx (E4.basis j)).symm

end Coeff

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.sec (h : b.PolynomialOrder τ n f) (hv : b.EventuallySmooth) :
    ∀ᶠ i in b.filter, SmoothSection (b.bundle i) τ (f i) b.dom := by
  induction h with
  | @coeff _ _ _ _ τ F h =>
    filter_upwards [hv, h.ev_slice] with i hi hs
    exact hi.2.1.comp b.dom_open τ (fun z => F (.at i, z)) hs.1 hs.2
  | covariantJetFamily L => exact hv.mono fun _ hi => hi.2.2.covariantJet_sec hi.1 L
  | mono _ _ ih => exact ih
  | congr _ he ih =>
    exact (ih.and he).mono fun _ hi => hi.1.congr fun _ hx => (hi.2 _ hx).symm
  | add _ _ ih ih' => exact (ih.and ih').mono fun _ hi => hi.1.add hi.2
  | lin _ υ A he ih => exact ih.mono fun _ hi => hi.linear υ A he
  | bil _ _ ψ B he ih ih' =>
    exact (ih.and ih').mono fun _ hi => hi.1.bilinear hi.2 ψ B he

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.dv (h : b.PolynomialOrder τ n f) (hv : b.EventuallySmooth)
    (hq : b.PolynomialGradient) (j : Fin 4) :
    b.PolynomialOrder τ (n + 1) (fun i => RadialGauge.dv (b.bundle i) (b.connection i) τ j (f i)) := by
  induction h with
  | coeff h => exact h.dv_poly hv hq j
  | covariantJetFamily L => exact .covariantJetFamily (j :: L)
  | mono _ hnm ih => exact ih.mono (Nat.succ_le_succ hnm)
  | congr _ he ih =>
    refine ih.congr (he.mono fun i hi x hx => ?_)
    exact covariantDeriv_congr _ _ _ b.dom_open (fun _ hy => hi _ hy) hx (E4.basis j)
  | add h h' ih ih' =>
    refine (ih.add ih').congr ?_
    filter_upwards [hv, h.sec hv, h'.sec hv] with i hi hs hs' x hx
    exact (covariantDeriv_add hi.1 hs hs' hx (E4.basis j)).symm
  | lin h υ A he ih =>
    refine (ih.lin υ A he).congr ?_
    filter_upwards [hv, h.sec hv] with i hi hs x hx
    exact (covariantDeriv_linear hi.1 hs υ A he hx (E4.basis j)).symm
  | bil h h' ψ B he ih ih' =>
    have hl := ih.bil h' ψ B he
    have hr := h.bil ih' ψ B he
    rw [Nat.add_right_comm] at hl
    refine (hl.add hr).congr ?_
    filter_upwards [hv, h.sec hv, h'.sec hv] with i hi hs hs' x hx
    exact (covariantDeriv_bilinear hi.1 hs hs' ψ B he hx (E4.basis j)).symm

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.covariantDeriv (h : b.PolynomialOrder τ n f) (hv : b.EventuallySmooth)
    (hq : b.PolynomialGradient)
    {X : ι → E4 → E4} (hX : b.PolynomialOrder (SmoothGroupHom.trivialGL G E4) 0 X) :
    b.PolynomialOrder τ (n + 1) (fun i x => RadialGauge.covariantDeriv (b.bundle i) (b.connection i) τ (X i x) (f i) x) := by
  exact (PolynomialOrder.sum_all fun j => (hX.coord j).smul0 (h.dv hv hq j)).congr
    (.of_forall fun i x _ => (covariantDeriv_eq_sum (b.bundle i) (b.connection i) τ (X i x) (f i) x).symm)

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.covariantJet (h : b.PolynomialOrder τ n f) (hv : b.EventuallySmooth)
    (hq : b.PolynomialGradient) (L : List (Fin 4)) :
    b.PolynomialOrder τ (n + L.length) (fun i => RadialGauge.covariantJet (b.bundle i) (b.connection i) τ L (f i)) := by
  induction L with
  | nil => exact h
  | cons j _ ih => exact ih.dv hv hq j

/-!
## Commutators

The commutator gains a weight under the curvature bound. This requires
that derivatives of the vector fields are themselves weight zero, not
just weight one; ensured here by using coefficients independent of q.
-/

lemma PolynomialOrder.curvature
    (hcurv : ∀ k j, b.PolynomialOrder (Lie.Ad G) 1 (fun i => curvatureComponents (b.bundle i) (b.connection i) k j))
    {X Y : ι → E4 → E4}
    (hX : b.PolynomialOrder (SmoothGroupHom.trivialGL G E4) 0 X)
    (hY : b.PolynomialOrder (SmoothGroupHom.trivialGL G E4) 0 Y) :
    b.PolynomialOrder (Lie.Ad G) 1 (fun i x => (b.bundle i).curvature (b.connection i) x ![X i x, Y i x]) := by
  exact PolynomialOrder.alt_expand (fun i => (b.bundle i).curvature (b.connection i)) (fun j _ _ => E4.basis j) hcurv
    (fun j => hX.coord j) (fun j => hY.coord j)
    (.of_forall fun _ _ _ => E4.sum_smul_basis _) (.of_forall fun _ _ _ => E4.sum_smul_basis _)

/-- Covariant derivative along a cloud vector field. -/
abbrev D (b : BootstrapData ι G Q W) (τ : G →G (T ≃L[ℝ] T)) (X : FilterLimit b.filter × E4 → E4)
    (f : ι → E4 → T) : ι → E4 → T :=
  fun i x => covariantDeriv (b.bundle i) (b.connection i) τ (X (.at i, x)) (f i) x

omit [FiniteDimensional ℝ (Lie G)] in
lemma dLie_equiv (τ : G →G (T ≃L[ℝ] T)) (g : G) (z : Lie G) (y : T) :
    τ.dLie (Lie.Ad G g z) (τ g y) = τ g (τ.dLie z y) := by
  have h : (τ.comp (SmoothGroupHom.conj g)).dLie z (τ g y) = τ g (τ.dLie z y) := by
    refine SmoothGroupHom.dLie_link τ _ (τ g).toContinuousLinearMap ?_ z y
    intro a u
    change (τ g * τ a) u = (τ (g * a * g⁻¹) * τ g) u
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  rw [SmoothGroupHom.dLie_comp] at h
  exact h

lemma PolynomialOrder.dLie {z : ι → E4 → Lie G}
    (hz : b.PolynomialOrder (Lie.Ad G) m z) (h : b.PolynomialOrder τ n f) :
    b.PolynomialOrder τ (m + n) (fun i x => τ.dLie (z i x) (f i x)) :=
  hz.bil h τ τ.dLie (dLie_equiv τ)

lemma PolynomialOrder.covariantDeriv_comm (h : b.PolynomialOrder τ n f)
    (hv : b.EventuallySmooth) (hq : b.PolynomialGradient)
    (hcurv : ∀ k j, b.PolynomialOrder (Lie.Ad G) 1 (fun i => curvatureComponents (b.bundle i) (b.connection i) k j))
    {X Y : FilterLimit b.filter × E4 → E4} (hX : b.SmoothCoefficient X) (hY : b.SmoothCoefficient Y) :
    b.PolynomialOrder τ (n + 1) (fun i x => b.D τ X (b.D τ Y f) i x - b.D τ Y (b.D τ X f) i x) := by
  have hbr := (hY.fderiv_poly.clm_apply_trivial hX.field).sub
    (hX.fderiv_poly.clm_apply_trivial hY.field)
  have hact := (PolynomialOrder.curvature hcurv hX.field hY.field).dLie h
  rw [Nat.add_comm 1] at hact
  refine (hact.add (h.covariantDeriv hv hq hbr)).congr ?_
  filter_upwards [hv, h.sec hv, hX.contDiffOn, hY.contDiffOn] with i hi hs hx hy x hm
  exact (covariantDeriv_comm_field hi.1 hs hx hy hm).symm

/-!
## Growth of weighted fields

A uniform pointwise bound through weight n with growth M (meaning that
a field of weight k ≤ n is O(M^k)) follows from bounds on the w-jets
through the same weight. We specialize this elementary induction to
M ≡ 1 and, through weight one only, M = 1+‖w‖.
-/

open Metric in
omit [NormedSpace ℝ T] [FiniteDimensional ℝ T] in
/-- Coefficients have a common bound on compact ranges in the family tail. -/
private lemma cloud_bound {l : Filter ι} {X : Type} [TopologicalSpace X]
    {F : FilterLimit l × X → T} {K : Set X}
    (hK : IsCompact K) (h : ∀ x ∈ K, ContinuousAt F (.limitPoint, x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ x ∈ K, ‖F (.at i, x)‖ < C := by
  have hc : ContinuousOn (fun x => F (.limitPoint, x)) K := fun x hx =>
    (FilterLimit.continuousAt_limitPoint_prod.mp (h x hx)).1.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  let D := max 0 (C + 1)
  have hD : C < D := (lt_add_one C).trans_le (le_max_right ..)
  refine ⟨D, le_max_left .., FilterLimit.eventually_forall_of_isCompact
    (P := fun z => ‖F z‖ < D) hK ?_⟩
  exact fun x hx => (h x hx).norm.eventually (gt_mem_nhds ((hC x hx).trans_lt hD))

open Metric in
omit [FiniteDimensional ℝ (Lie G)] in
lemma Coeff.bound {F : FilterLimit b.filter × E4 × Q → T} (h : b.Coeff τ F) (hb : b.FieldBounded)
    (s : ℝ) (hs : 0 < s) (hsr : s < b.radius) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in b.filter, ∀ x ∈ region b.punctured s,
      ‖F (.at i, x, b.q i x)‖ ≤ C := by
  obtain ⟨K, hK⟩ := hb s hs hsr
  have hlim : ∀ z ∈ closedBall 0 s ×ˢ closedBall 0 K, ContinuousAt F (.limitPoint, z) := by
    rintro ⟨x, y⟩ ⟨hx, -⟩
    exact (h.lim x ((mem_closedBall_zero_iff.mp hx).trans_lt hsr) y).continuousAt
  obtain ⟨C, hC, hF⟩ := cloud_bound ((isCompact_closedBall ..).prod (isCompact_closedBall ..)) hlim
  exact ⟨C, hC, (hF.and hK).mono fun i hi x hx =>
    (hi.1 (x, b.q i x) ⟨mem_closedBall_zero_iff.mpr hx.1.le,
      mem_closedBall_zero_iff.mpr (hi.2 x hx)⟩).le⟩

omit [FiniteDimensional ℝ (Lie G)] in
private lemma PolynomialOrder.growth_of_jet_bounds (h : b.PolynomialOrder τ n f) (hb : b.FieldBounded)
    (s : ℝ) (hs : 0 < s) (hsr : s < b.radius)
    (N : ℕ) (M : ι → E4 → ℝ) (hM : ∀ i x, 1 ≤ M i x)
    (hj : ∀ L : List (Fin 4), L.length + 1 ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in b.filter, ∀ x ∈ region b.punctured s,
        ‖b.covariantJetFamily L i x‖ ≤ C * M i x ^ (L.length + 1))
    (hn : n ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in b.filter, ∀ x ∈ region b.punctured s,
      ‖f i x‖ ≤ C * M i x ^ n := by
  induction h with
  | coeff h => simpa only [pow_zero, mul_one] using h.bound hb s hs hsr
  | covariantJetFamily L => exact hj L hn
  | mono _ hnm ih =>
    obtain ⟨C, hC, hu⟩ := ih (hnm.trans hn)
    exact ⟨C, hC, hu.mono fun i hi x hx => (hi x hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hM i x) hnm) hC)⟩
  | congr _ he ih =>
    obtain ⟨C, hC, hu⟩ := ih hn
    refine ⟨C, hC, (hu.and he).mono fun _ hi x hx => ?_⟩
    rw [← hi.2 x (region_mono hsr.le hx)]
    exact hi.1 x hx
  | add _ _ ih ih' =>
    obtain ⟨C, hC, hu⟩ := ih hn
    obtain ⟨D, hD, hv⟩ := ih' hn
    refine ⟨C + D, add_nonneg hC hD, (hu.and hv).mono fun _ hi x hx => ?_⟩
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add (hi.1 x hx) (hi.2 x hx))
  | lin _ _ A _ ih =>
    obtain ⟨C, hC, hu⟩ := ih hn
    refine ⟨‖A‖ * C, mul_nonneg (norm_nonneg _) hC, hu.mono fun _ hi x hx => ?_⟩
    rw [mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hi x hx) (norm_nonneg _))
  | bil _ _ _ B _ ih ih' =>
    obtain ⟨C, hC, hu⟩ := ih (by omega)
    obtain ⟨D, hD, hv⟩ := ih' (by omega)
    refine ⟨‖B‖ * (C * D), mul_nonneg (norm_nonneg _) (mul_nonneg hC hD),
      (hu.and hv).mono fun _ hi x hx => ?_⟩
    apply (B.le_opNorm₂ ..).trans
    rw [mul_assoc, mul_assoc, pow_add, mul_mul_mul_comm C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hi.1 x hx) (hi.2 x hx) (norm_nonneg _)
      ((norm_nonneg _).trans (hi.1 x hx))) (norm_nonneg _)

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.growth (h : b.PolynomialOrder τ 1 f) (hb : b.FieldBounded) (s : ℝ)
    (hs : 0 < s) (hsr : s < b.radius) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in b.filter, ∀ x ∈ region b.punctured s,
      ‖f i x‖ ≤ C * (1 + ‖b.w i x‖) := by
  simpa only [pow_one] using h.growth_of_jet_bounds hb s hs hsr 1 (fun i x => 1 + ‖b.w i x‖)
    (fun _ _ => le_add_of_nonneg_right (norm_nonneg _)) (fun L hL => by
      obtain rfl : L = [] := by simpa using hL
      simp only [List.length_nil, Nat.zero_add, pow_one]
      exact ⟨1, zero_le_one, .of_forall fun _ _ _ => by
        rw [one_mul]; exact le_add_of_nonneg_left zero_le_one⟩)
    le_rfl

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.bound_of_wjet (h : b.PolynomialOrder τ n f) (hb : b.FieldBounded)
    (s : ℝ) (hs : 0 < s) (hsr : s < b.radius)
    (hj : ∀ L : List (Fin 4), L.length + 1 ≤ n →
      ∃ C : ℝ, ∀ᶠ i in b.filter, ∀ x ∈ region b.punctured s, ‖b.covariantJetFamily L i x‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ i in b.filter, ∀ x ∈ region b.punctured s, ‖f i x‖ ≤ C := by
  have h' := h.growth_of_jet_bounds hb s hs hsr n (fun _ _ => 1) (fun _ _ => le_rfl)
  simp only [one_pow, mul_one] at h'
  obtain ⟨C, -, hC⟩ := h' (fun L hL => by
    obtain ⟨D, hD⟩ := hj L hL
    exact ⟨max 0 D, le_max_left .., hD.mono fun _ hi x hx => (hi x hx).trans (le_max_right ..)⟩)
    le_rfl
  exact ⟨C, hC⟩

omit [FiniteDimensional ℝ (Lie G)] in
lemma PolynomialOrder.bound (h : b.PolynomialOrder τ 0 f) (hb : b.FieldBounded) (s : ℝ)
    (hs : 0 < s) (hsr : s < b.radius) :
    ∃ C : ℝ, ∀ᶠ i in b.filter, ∀ x ∈ region b.punctured s, ‖f i x‖ ≤ C :=
  h.bound_of_wjet hb s hs hsr (fun _ _ => by omega)

end BootstrapData
end Yamabe.Uhlenbeck.Estimates

end

end

end OAI
