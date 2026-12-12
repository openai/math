module

public import OAI.NumberTheory.Transcendence.MixedTate.Transfers.Operations
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Rational finite correspondences

`Corr S X`: rational span of effective correspondences `Cycle S X`.
Concretely this is a subspace of the vector space of all functions
`GP S → (GP X →₀ ℚ)`. We derive the universal property of rationalization
(without assuming freeness of `Cycle S X`) and provide the bilinear composition.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Transfers

variable {k : Type} [Field k]
variable {S T X Y Z : SchFT k}

section QCount
variable {α β : Type*}

/-- Multiset to formal rational linear combination. -/
def qcount : Multiset α →+ (α →₀ ℚ) :=
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℚ)).comp
      (@Multiset.toFinsupp α (Classical.typeDecidableEq _)).toAddMonoidHom

lemma qcount_apply [DecidableEq α] (m : Multiset α) (a : α) :
    qcount m a = (m.count a : ℚ) := by
  unfold qcount
  rw [show Classical.typeDecidableEq α = ‹DecidableEq α› from Subsingleton.elim ..]
  rfl

lemma qcount_injective : Function.Injective (qcount (α := α)) := by
  classical
  intro m n h
  ext a
  simpa [qcount_apply] using DFunLike.congr_fun h a

@[simp] lemma qcount_singleton (a : α) : qcount {a} = Finsupp.single a 1 := by
  classical
  ext b
  by_cases a = b
  · subst b; simp [qcount_apply]
  · simp [qcount_apply, *, Ne.symm]

lemma qcount_bind (m : Multiset α) (f : α → Multiset β) :
    qcount (m.bind f) =
      Finsupp.linearCombination ℚ (fun a => qcount (f a)) (qcount m) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih => simp [ih, ← Multiset.singleton_add]

lemma qcount_map (m : Multiset α) (f : α → β) :
    qcount (m.map f) = (qcount m).mapDomain f := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih => simp [ih, ← Multiset.singleton_add, Finsupp.mapDomain_add]

end QCount

def Cycle.weights : Cycle S X →+ (GP S → GP X →₀ ℚ) :=
  AddMonoidHom.pi (fun s => qcount.comp (Cycle.eval s))

def rationalSubspace (S X : SchFT k) : Submodule ℚ (GP S → GP X →₀ ℚ) :=
  Submodule.span ℚ (Set.range Cycle.weights)

/-- Rational finite correspondences. -/
def Corr (S X : SchFT k) := ↥(rationalSubspace S X)

namespace Corr

instance : AddCommGroup (Corr S X) :=
  inferInstanceAs (AddCommGroup ↥(rationalSubspace S X))

instance : Module ℚ (Corr S X) :=
  inferInstanceAs (Module ℚ ↥(rationalSubspace S X))

instance : FunLike (Corr S X) (GP S) (GP X →₀ ℚ) where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

def eval (s : GP S) : Corr S X →ₗ[ℚ] (GP X →₀ ℚ) where
  toFun c := c s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma eval_apply (s : GP S) (c : Corr S X) : eval s c = c s := rfl

@[ext] lemma ext {c d : Corr S X} (h : ∀ s : GP S, c s = d s) : c = d :=
  DFunLike.ext _ _ h

@[simp] lemma zero_apply (s : GP S) : (0 : Corr S X) s = 0 := rfl
@[simp] lemma add_apply (c d : Corr S X) (s : GP S) : (c + d) s = c s + d s := rfl
@[simp] lemma neg_apply (c : Corr S X) (s : GP S) : (-c) s = -c s := rfl
@[simp] lemma sub_apply (c d : Corr S X) (s : GP S) : (c - d) s = c s - d s := rfl
@[simp] lemma smul_apply (a : ℚ) (c : Corr S X) (s : GP S) : (a • c) s = a • c s := rfl
@[simp] lemma nsmul_apply (a : ℕ) (c : Corr S X) (s : GP S) : (a • c) s = a • c s := rfl
@[simp] lemma zsmul_apply (a : ℤ) (c : Corr S X) (s : GP S) : (a • c) s = a • c s := rfl
@[simp] lemma sum_apply {ι : Type*} (t : Finset ι) (c : ι → Corr S X) (s : GP S) :
    (∑ i ∈ t, c i) s = ∑ i ∈ t, c i s :=
  map_sum (eval s) c t

end Corr

namespace Cycle

def toCorr : Cycle S X →+ Corr S X where
  toFun c := ⟨weights c, Submodule.subset_span ⟨c, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero weights)
  map_add' _ _ := Subtype.ext (map_add weights _ _)

@[simp] lemma toCorr_apply (c : Cycle S X) (s : GP S) :
    c.toCorr s = qcount (c s) := rfl

lemma toCorr_injective : Function.Injective (toCorr (S := S) (X := X)) :=
  fun _ _ e => ext fun s => qcount_injective (DFunLike.congr_fun e s)

end Cycle

namespace Corr

lemma span_all : Submodule.span ℚ (Set.range (Cycle.toCorr (S := S) (X := X))) = ⊤ := by
  apply top_unique
  rintro ⟨x, hx⟩ -
  change x ∈ Submodule.span ℚ (Set.range Cycle.weights) at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨c, rfl⟩ := hx; exact Submodule.subset_span ⟨c, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

lemma linear_ext {f g : Corr S X →ₗ[ℚ] V}
    (h : ∀ c : Cycle S X, f c.toCorr = g c.toCorr) : f = g :=
  LinearMap.ext_on span_all (by rintro _ ⟨c, rfl⟩; exact h c)

@[elab_as_elim] lemma induction {p : Corr S X → Prop} (c : Corr S X)
    (cycle : ∀ d : Cycle S X, p d.toCorr) (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (a : ℚ) x, p x → p (a • x)) : p c := by
  have : c ∈ Submodule.span ℚ (Set.range Cycle.toCorr) := by rw [span_all]; trivial
  induction this using Submodule.span_induction with
  | mem x hx => obtain ⟨d, rfl⟩ := hx; exact cycle d
  | zero => simpa using cycle 0
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | smul _ _ _ hx => exact smul _ _ hx

open Algebra.GrothendieckAddGroup in
lemma exists_desc (f : Cycle S X →+ V) :
    ∃ F : Corr S X →ₗ[ℚ] V, ∀ c : Cycle S X, F c.toCorr = f c := by
  let : DivisibleBy V ℤ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn v
    exact ⟨(n : ℚ)⁻¹ • v, by
      beta_reduce; rw [← Int.cast_smul_eq_zsmul ℚ]; exact smul_inv_smul₀ (Int.cast_ne_zero.mpr hn) _⟩)
  have lift_tc (c : Cycle S X) : lift Cycle.toCorr (of c) = c.toCorr :=
    DFunLike.congr_fun (lift.symm_apply_apply Cycle.toCorr) c
  have hi : Function.Injective (lift (Cycle.toCorr (S := S) (X := X))) := by
    unfold lift
    dsimp
    rw [AddSubmonoid.LocalizationMap.lift_injective_iff]
    intro x y
    constructor
    · exact fun h => by
        -- evaluate lifted map
        rw [← lift_tc x, ← lift_tc y]; exact congrArg _ h
    · exact fun h => congrArg _ (Cycle.toCorr_injective h)
  obtain ⟨F, e⟩ := (Module.Baer.of_divisible V).extension_property_addMonoidHom _ hi (lift f)
  refine ⟨F.toRatLinearMap, fun c => ?_⟩
  rw [← lift_tc c]
  exact (DFunLike.congr_fun e (of c)).trans
    (DFunLike.congr_fun (lift.symm_apply_apply f) c)

/-- Extend an additive map defined on effective correspondences by linearity. -/
def desc (f : Cycle S X →+ V) : Corr S X →ₗ[ℚ] V :=
  (exists_desc f).choose

@[simp] lemma desc_toCorr (f : Cycle S X →+ V) (c : Cycle S X) : desc f c.toCorr = f c :=
  (exists_desc f).choose_spec c

section Desc₂
variable (f : Cycle S X → Cycle T Y → V)
  (left : ∀ x y z, f (x + y) z = f x z + f y z)
  (right : ∀ x y z, f x (y + z) = f x y + f x z)

def desc₂ : Corr S X →ₗ[ℚ] Corr T Y →ₗ[ℚ] V :=
  desc (AddMonoidHom.mk'
    (fun x => desc (AddMonoidHom.mk' (f x) (right x))) (by
      intro x y
      apply linear_ext
      intro z
      simp only [LinearMap.add_apply, desc_toCorr]
      exact left x y z))

@[simp] lemma desc₂_toCorr (c : Cycle S X) (d : Cycle T Y) :
    desc₂ f left right c.toCorr d.toCorr = f c d := by
  unfold desc₂
  rw [desc_toCorr]
  exact desc_toCorr _ _
end Desc₂

/-- Composition, diagrammatic order. -/
def comp : Corr S X →ₗ[ℚ] Corr X Y →ₗ[ℚ] Corr S Y :=
  desc₂ (fun c d => (c.comp d).toCorr)
    (fun _ _ _ => by rw [Cycle.add_comp, map_add])
    (fun _ _ _ => by rw [Cycle.comp_add, map_add])

@[simp] lemma comp_toCorr (c : Cycle S X) (d : Cycle X Y) :
    c.toCorr.comp d.toCorr = (c.comp d).toCorr :=
  desc₂_toCorr ..

lemma comp_apply (c : Corr S X) (d : Corr X Y) (s : GP S) :
    c.comp d s = Finsupp.linearCombination ℚ d (c s) := by
  induction c using Corr.induction with
  | add _ _ h h' => simp [h, h']
  | smul _ _ h => simp [h]
  | cycle c =>
    induction d using Corr.induction with
    | add x y h h' =>
      rw [map_add, add_apply, h, h', ← LinearMap.add_apply]
      congr 1
      ext
      simp
    | smul a x h =>
      rw [map_smul, smul_apply, h, ← LinearMap.smul_apply]
      congr 1
      ext
      simp
    | cycle d =>
      rw [comp_toCorr]
      exact qcount_bind (c s) d

lemma assoc (c : Corr S X) (d : Corr X Y) (e : Corr Y Z) :
    (c.comp d).comp e = c.comp (d.comp e) := by
  induction c using Corr.induction with
  | add _ _ h h' => simp [h, h']
  | smul _ _ h => simp [h]
  | cycle c =>
    induction d using Corr.induction with
    | add _ _ h h' => simp [h, h']
    | smul _ _ h => simp [h]
    | cycle d =>
      induction e using Corr.induction with
      | add _ _ h h' => rw [map_add, map_add, map_add, h, h']
      | smul _ _ h => rw [map_smul, map_smul, map_smul, h]
      | cycle e => simp [Cycle.assoc]

def graph (f : S ⟶ X) : Corr S X :=
  (Cycle.graph f).toCorr

lemma graph_injective [IsReduced S.X] :
    Function.Injective (graph : (S ⟶ X) → _) :=
  Cycle.toCorr_injective.comp Cycle.graph_injective

@[simp] lemma graph_apply (f : S ⟶ X) (s : GP S) :
    graph f s = Finsupp.single (f.pt s) 1 :=
  qcount_singleton _

lemma graph_comp (f : S ⟶ X) (g : X ⟶ Y) :
    graph (f ≫ g) = (graph f).comp (graph g) := by
  simp [graph, Cycle.graph_comp, Cycle.pre_graph]

lemma graph_comp_toCorr (f : T ⟶ S) (c : Cycle S X) :
    (graph f).comp c.toCorr = (Cycle.pre f c).toCorr := by
  simp [graph, Cycle.graph_comp]

lemma toCorr_comp_graph (c : Cycle S X) (f : X ⟶ Y) :
    c.toCorr.comp (graph f) = (Cycle.post f c).toCorr := by
  simp [graph, Cycle.comp_graph]

@[simp] lemma graph_comp_apply (f : T ⟶ S) (c : Corr S X) (t : GP T) :
    (graph f).comp c t = c (f.pt t) := by
  simp [comp_apply]

lemma comp_graph_apply (c : Corr S X) (f : X ⟶ Y) (s : GP S) :
    c.comp (graph f) s = (c s).mapDomain f.pt := by
  rw [comp_apply]
  suffices Finsupp.linearCombination ℚ (graph f) = Finsupp.lmapDomain ℚ ℚ f.pt by
    rw [this]; rfl
  ext
  simp

@[simp] lemma id_comp (c : Corr S X) : (graph (𝟙 S)).comp c = c :=
  ext fun _ => by simp

@[simp] lemma comp_id (c : Corr S X) : c.comp (graph (𝟙 X)) = c :=
  ext fun s => by
    rw [comp_graph_apply, show (𝟙 X : X ⟶ X).pt = (id : GP X → _) from
      funext (SFT.pt_id ·), Finsupp.mapDomain_id]

end Corr
end OAI.NumberTheory.Transcendence.MixedTate.Transfers
