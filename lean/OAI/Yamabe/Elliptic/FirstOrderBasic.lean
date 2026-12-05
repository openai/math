module

public import OAI.Yamabe.Elliptic.FirstOrderDef
import OAI.Yamabe.Manifolds.Bundle.SectionTests
import OAI.Yamabe.Manifolds.ChartCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Linear

namespace OAI

public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Elliptic

open Manifolds
open Filter Set
open scoped Topology NormedInstances

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### Shared helpers -/

theorem va_one_const {n} {x : X} {c : V} :
    (1 : VectorBundle X V).SmoothSectionAt n (fun _ => c) x :=
  Bundle.smoothSectionAt_one.mpr smoothAt_const

theorem va_one_hom_const {n} {x : X} (c : V →L[ℝ] W) :
    ((1 : VectorBundle X V).hom 1).SmoothSectionAt n (fun _ => c) x :=
  va_one_const

private theorem diff_functional [RegularModel X ⊤] {f : X → V} {x : X}
    (ξ : V →L[ℝ] ℝ) (hf : SmoothAt 1 f x) :
    diff (ξ ∘ f) x = ξ ∘L diff f x := by
  have hξ : SmoothAt 1 ξ (f x) := smoothAt_id.clm ξ
  rw [diff_comp hξ hf, diff_selfModel, ξ.fderiv]

/-! ### Operator algebra -/

section

variable {P : VectorBundle X V} {Q : VectorBundle X W}
variable {T : Type*} [TopologicalSpace T] [Space T]
variable {x : X} {s : Set T}
variable {V' W' : Type*}
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup W'] [NormedSpace ℝ W']
variable {P' : VectorBundle X V'} {Q' : VectorBundle X W'}

theorem firstOrder_zero : FirstOrder P Q 0 0 where
  smooth _ := Bundle.smoothSectionAt_zero
  add _ _ := (add_zero _).symm
  leibniz _ _ := by simp

/-- Order-zero multiplication (application of a bundle morphism). -/
theorem firstOrder_mul {f : X → V →L[ℝ] W}
    (hf : (P.hom Q).SmoothSection ⊤ f) :
    FirstOrder P Q (fun u x => f x (u x)) 0 where
  smooth hu := (hf _).clm_apply hu
  add _ _ := map_add _ _ _
  leibniz _ _ := by simp

namespace FirstOrder

variable {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}
variable (h : FirstOrder P Q D σ)
include h

section
variable {D' : (X → V) → X → W} {σ' : X → (E →L[ℝ] ℝ) → V → W}

theorem plus (h' : FirstOrder P Q D' σ') :
    FirstOrder P Q (D + D') (σ + σ') where
  smooth hu := (h.smooth hu).add (h'.smooth hu)
  add hu hv := by
    simp only [Pi.add_apply, h.add hu hv, h'.add hu hv]
    exact add_add_add_comm _ _ _ _
  leibniz hf hu := by
    simp only [Pi.add_apply, h.leibniz hf hu, h'.leibniz hf hu, smul_add]
    exact add_add_add_comm _ _ _ _

theorem negative : FirstOrder P Q (-D) (-σ) where
  smooth hu := (h.smooth hu).neg
  add hu hv := by simp only [Pi.neg_apply, h.add hu hv, neg_add]
  leibniz hf hu := by simp only [Pi.neg_apply, h.leibniz hf hu, neg_add, smul_neg]

theorem minus (h' : FirstOrder P Q D' σ') :
    FirstOrder P Q (D - D') (σ - σ') := by
  simpa only [sub_eq_add_neg] using h.plus h'.negative

/-- Replace an operator if it agrees on C¹ germs. -/
theorem of_eq (hP : P.Regular ⊤)
    (heq : ∀ {x u}, P.SmoothSectionAt 1 u x → D u x = D' u x) :
    FirstOrder P Q D' σ where
  smooth hu := by
    refine (h.smooth hu).congr_of_eventuallyEq (Filter.EventuallyEq.symm ?_)
    filter_upwards [hu.eventually (hP _)] with y hy
    exact heq (hy.of_le le_top)
  add hu hv := by
    rw [← heq hu, ← heq hv, ← h.add hu hv]; exact (heq (hu.add hv)).symm
  leibniz hf hu := by
    rw [← heq hu, ← h.leibniz hf hu]; exact (heq (hu.smul hf)).symm

end

theorem post {f : X → W →L[ℝ] W'}
    (hf : (Q.hom Q').SmoothSection ⊤ f) :
    FirstOrder P Q' (fun u x => f x (D u x)) (fun x ξ v => f x (σ x ξ v)) where
  smooth hu := (hf _).clm_apply (h.smooth hu)
  add hu hv := by rw [h.add hu hv, map_add]
  leibniz hg hu := by rw [h.leibniz hg hu, map_add, map_smul]

theorem pre {f : X → V' →L[ℝ] V}
    (hf : (P'.hom P).SmoothSection ⊤ f) :
    FirstOrder P' Q (fun u => D (fun x => f x (u x))) (fun x ξ v => σ x ξ (f x v)) where
  smooth hu := h.smooth ((hf _).clm_apply hu)
  add hu hv := by
    rw [← h.add (((hf _).of_le le_top).clm_apply hu) (((hf _).of_le le_top).clm_apply hv)]
    simp only [Pi.add_apply, map_add]
    rfl
  leibniz hg hu := by
    rw [← h.leibniz hg (((hf _).of_le le_top).clm_apply hu)]
    simp only [Pi.smul_apply', map_smul]
    rfl

/-- Operator on left input component, ignoring right component. -/
theorem left (P' : VectorBundle X V') :
    FirstOrder (P.sum P') Q (fun u => D (fun x => (u x).1)) (fun x ξ v => σ x ξ v.1) where
  smooth hu := h.smooth hu.fst
  add hu hv := h.add hu.fst hv.fst
  leibniz hf hu := h.leibniz hf hu.fst

theorem right (P' : VectorBundle X V') :
    FirstOrder (P'.sum P) Q (fun u => D (fun x => (u x).2)) (fun x ξ v => σ x ξ v.2) where
  smooth hu := h.smooth hu.snd
  add hu hv := h.add hu.snd hv.snd
  leibniz hf hu := h.leibniz hf hu.snd

theorem pair {D' σ'} (h' : FirstOrder P Q' D' σ') :
    FirstOrder P (Q.sum Q')
      (fun u x => (D u x, D' u x))
      (fun x ξ v => (σ x ξ v, σ' x ξ v)) where
  smooth hu := (h.smooth hu).prodMk (h'.smooth hu)
  add hu hv := Prod.ext (h.add hu hv) (h'.add hu hv)
  leibniz hf hu := Prod.ext (h.leibniz hf hu) (h'.leibniz hf hu)

theorem prod {D' σ'} (h' : FirstOrder P' Q' D' σ') :
    FirstOrder (P.sum P') (Q.sum Q')
      (fun u x => (D (fun y => (u y).1) x, D' (fun y => (u y).2) x))
      (fun x ξ v => (σ x ξ v.1, σ' x ξ v.2)) :=
  (h.left P').pair (h'.right P)

/-- Constant family on a set. -/
theorem familyOn (s : Set T) :
    FirstOrderFamilyOn P Q (fun _ => D) (fun _ => σ) s where
  op _ := h
  smooth {_} _ {_ _} hu := (h.smooth hu).pull_smoothWithin smoothWithin_snd

/-- Constant family. -/
theorem family :
    FirstOrderFamily P Q (fun _ : T => D) (fun _ => σ) := h.familyOn _

end FirstOrder

theorem FirstOrder.fst {D σ} (h : FirstOrder P (Q.sum Q') D σ) :
    FirstOrder P Q (fun u x => (D u x).1) (fun x ξ v => (σ x ξ v).1) where
  smooth hu := (h.smooth hu).fst
  add hu hv := congrArg Prod.fst (h.add hu hv)
  leibniz hf hu := congrArg Prod.fst (h.leibniz hf hu)

theorem FirstOrder.snd {D σ} (h : FirstOrder P (Q.sum Q') D σ) :
    FirstOrder P Q' (fun u x => (D u x).2) (fun x ξ v => (σ x ξ v).2) where
  smooth hu := (h.smooth hu).snd
  add hu hv := congrArg Prod.snd (h.add hu hv)
  leibniz hf hu := congrArg Prod.snd (h.leibniz hf hu)

/-- Restrict a parameter-dependent section to a slice. -/
theorem va_slice {n} {u : T → X → V} {t}
    (hu : (P.pull Prod.snd).SmoothSectionWithin n (Function.uncurry u) (s ×ˢ univ) (t,x))
    (ht : t ∈ s) : P.SmoothSectionAt n (u t) x :=
  hu.pull (smoothWithin_const.prodMk smoothWithin_id) fun _ _ => ⟨ht, mem_univ _⟩

theorem vsm_slice {n} {u : T → X → V} {t}
    (hu : (P.pull Prod.snd).SmoothSectionOn n (Function.uncurry u) (s ×ˢ univ))
    (ht : t ∈ s) : P.SmoothSection n (u t) :=
  fun _ => va_slice (hu _ ⟨ht, mem_univ _⟩) ht

theorem firstOrderFamilyOn_zero : FirstOrderFamilyOn P Q 0 0 s :=
  firstOrder_zero.familyOn _

theorem firstOrderFamilyOn_mul {f : T → X → V →L[ℝ] W}
    (hf : ((P.hom Q).pull Prod.snd).SmoothSectionOn ⊤ (Function.uncurry f) (s ×ˢ univ)) :
    FirstOrderFamilyOn P Q (fun t u x => f t x (u x)) 0 s where
  op ht := firstOrder_mul (vsm_slice hf ht)
  smooth {_} ht {_ _} hu := by
    rw [← Bundle.hom_pull] at hf
    exact (hf _ ⟨ht, mem_univ _⟩).clm_apply (hu.pull_smoothWithin smoothWithin_snd)

namespace FirstOrderFamilyOn

variable {D : T → (X → V) → X → W} {σ : T → X → (E →L[ℝ] ℝ) → V → W}
variable (h : FirstOrderFamilyOn P Q D σ s)
include h

theorem plus {D' σ'} (h' : FirstOrderFamilyOn P Q D' σ' s) :
    FirstOrderFamilyOn P Q (D + D') (σ + σ') s where
  op ht := (h.op ht).plus (h'.op ht)
  smooth {_} ht {_ _} hu := (h.smooth ht hu).add (h'.smooth ht hu)

theorem negative : FirstOrderFamilyOn P Q (-D) (-σ) s where
  op ht := (h.op ht).negative
  smooth {_} ht {_ _} hu := (h.smooth ht hu).neg

theorem minus {D' σ'} (h' : FirstOrderFamilyOn P Q D' σ' s) :
    FirstOrderFamilyOn P Q (D - D') (σ - σ') s := by
  simpa only [sub_eq_add_neg] using h.plus h'.negative

/-- Replace a family if it agrees on C¹ germs. -/
theorem of_eq (hP : P.Regular ⊤) {D' : T → (X → V) → X → W}
    (heq : ∀ t ∈ s, ∀ {x u}, P.SmoothSectionAt 1 u x → D t u x = D' t u x) :
    FirstOrderFamilyOn P Q D' σ s where
  op ht := (h.op ht).of_eq hP (heq _ ht)
  smooth {t} ht {x u} hu := by
    refine (h.smooth ht hu).congr_of_eventuallyEq_of_mem
      (Filter.EventuallyEq.symm ?_) ⟨ht, mem_univ _⟩
    have htend : Tendsto Prod.snd (𝓝[s ×ˢ univ] (t,x)) (𝓝 x) :=
      continuous_snd.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin, htend.eventually (hu.eventually (hP _))] with z hz hy
    exact heq _ hz.1 (hy.of_le le_top)

theorem post {f : T → X → W →L[ℝ] W'}
    (hf : ((Q.hom Q').pull Prod.snd).SmoothSectionOn ⊤ (Function.uncurry f) (s ×ˢ univ)) :
    FirstOrderFamilyOn P Q' (fun t u x => f t x (D t u x))
      (fun t x ξ v => f t x (σ t x ξ v)) s where
  op ht := (h.op ht).post (vsm_slice hf ht)
  smooth {_} ht {_ _} hu := by
    rw [← Bundle.hom_pull] at hf
    exact (hf _ ⟨ht, mem_univ _⟩).clm_apply (h.smooth ht hu)

/-- Precompose with a fixed bundle morphism. See also `.pre` (Family). -/
theorem pre_const {f : X → V' →L[ℝ] V}
    (hf : (P'.hom P).SmoothSection ⊤ f) :
    FirstOrderFamilyOn P' Q (fun t u => D t (fun x => f x (u x)))
      (fun t x ξ v => σ t x ξ (f x v)) s where
  op ht := (h.op ht).pre hf
  smooth {_} ht {_ _} hu := h.smooth ht ((hf _).clm_apply hu)

theorem post_const {f : X → W →L[ℝ] W'}
    (hf : (Q.hom Q').SmoothSection ⊤ f) :
    FirstOrderFamilyOn P Q' (fun t u x => f x (D t u x))
      (fun t x ξ v => f x (σ t x ξ v)) s :=
  h.post (f := fun _ => f) (fun _ _ => (hf _).pull_smoothWithin smoothWithin_snd)

theorem left (P' : VectorBundle X V') :
    FirstOrderFamilyOn (P.sum P') Q
      (fun t u => D t (fun x => (u x).1))
      (fun t x ξ v => σ t x ξ v.1) s where
  op ht := (h.op ht).left P'
  smooth {_} ht {_ _} hu := h.smooth ht hu.fst

theorem right (P' : VectorBundle X V') :
    FirstOrderFamilyOn (P'.sum P) Q
      (fun t u => D t (fun x => (u x).2))
      (fun t x ξ v => σ t x ξ v.2) s where
  op ht := (h.op ht).right P'
  smooth {_} ht {_ _} hu := h.smooth ht hu.snd

theorem pair {D' σ'} (h' : FirstOrderFamilyOn P Q' D' σ' s) :
    FirstOrderFamilyOn P (Q.sum Q')
      (fun t u x => (D t u x, D' t u x))
      (fun t x ξ v => (σ t x ξ v, σ' t x ξ v)) s where
  op ht := (h.op ht).pair (h'.op ht)
  smooth {_} ht {_ _} hu := by
    rw [← Bundle.sum_pull]
    exact (h.smooth ht hu).prodMk (h'.smooth ht hu)

theorem prod {D' σ'} (h' : FirstOrderFamilyOn P' Q' D' σ' s) :
    FirstOrderFamilyOn (P.sum P') (Q.sum Q')
      (fun t u x => (D t (fun y => (u y).1) x, D' t (fun y => (u y).2) x))
      (fun t x ξ v => (σ t x ξ v.1, σ' t x ξ v.2)) s :=
  (h.left P').pair (h'.right P)

/-- Reparametrize along a smooth map. -/
theorem compose {T' : Type*} [TopologicalSpace T'] [Space T'] {s' : Set T'} {f : T' → T}
    (hf : SmoothOn ⊤ f s') (hfs : MapsTo f s' s) :
    FirstOrderFamilyOn P Q (D ∘ f) (σ ∘ f) s' where
  op ht := h.op (hfs ht)
  smooth {t} ht {x u} hu := by
    have hh : SmoothWithin ⊤ (fun z => (f z.1, z.2)) (s' ×ˢ univ) (t,x) :=
      ((hf _ ht).comp smoothWithin_fst fun _ hz => hz.1).prodMk smoothWithin_snd
    exact (h.smooth (hfs ht) hu).pull (p := fun z => (f z.1, z.2)) (y := (t,x))
      hh fun _ hz => ⟨hfs hz.1, hz.2⟩

theorem mono {s' : Set T} (hs : s' ⊆ s) :
    FirstOrderFamilyOn P Q D σ s' :=
  h.compose smoothOn_id hs

end FirstOrderFamilyOn

theorem FirstOrderFamilyOn.fst {D σ} (h : FirstOrderFamilyOn P (Q.sum Q') D σ s) :
    FirstOrderFamilyOn P Q (fun t u x => (D t u x).1) (fun t x ξ v => (σ t x ξ v).1) s where
  op ht := (h.op ht).fst
  smooth {_} ht {_ _} hu := by
    have hv := h.smooth ht hu
    rw [← Bundle.sum_pull] at hv
    exact hv.fst

theorem FirstOrderFamilyOn.snd {D σ} (h : FirstOrderFamilyOn P (Q.sum Q') D σ s) :
    FirstOrderFamilyOn P Q' (fun t u x => (D t u x).2) (fun t x ξ v => (σ t x ξ v).2) s where
  op ht := (h.op ht).snd
  smooth {_} ht {_ _} hu := by
    have hv := h.smooth ht hu
    rw [← Bundle.sum_pull] at hv
    exact hv.snd

end

section
open ContinuousLinearMap

/-! ### Linear algebra -/

/-- Induction by writing a map as a sum of rank-one terms. -/
@[elab_as_elim] theorem rankOne_induction [FiniteDimensional ℝ V]
    {motive : (V →L[ℝ] W) → Prop} (A : V →L[ℝ] W)
    (smulRight : ∀ (ξ : V →L[ℝ] ℝ) (w : W), motive (ξ.smulRight w))
    (add : ∀ L M, motive L → motive M → motive (L + M)) :
    motive A := by
  let b := Module.finBasis ℝ V
  have hh : A = ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (A (b i)) := by
    ext x
    rw [sum_apply]
    change A x = ∑ i, b.repr x i • A (b i)
    simp_rw [← map_smul, ← map_sum, Module.Basis.sum_repr]
  have h0 : motive 0 := by simpa using smulRight 0 0
  rw [hh]
  exact Finset.sum_induction _ _ add h0 fun _ _ => smulRight _ _

open Classical in
/-- Lift a symbol to a linear map on first derivatives. Defined without
hypotheses; agrees on elementary tensors for the symbol of an operator
(`FirstOrder.symbolLift_apply`). -/
def symbolLift (s : (E →L[ℝ] ℝ) → V → W) : (E →L[ℝ] V) →L[ℝ] W :=
  if h : ∃ L : (E →L[ℝ] V) →L[ℝ] W,
      ∀ (ξ : E →L[ℝ] ℝ) v, L (ξ.smulRight v) = s ξ v then
    h.choose
  else 0

theorem symbolLift_eq [FiniteDimensional ℝ E]
    {s : (E →L[ℝ] ℝ) → V → W} {L : (E →L[ℝ] V) →L[ℝ] W}
    (h : ∀ (ξ : E →L[ℝ] ℝ) v, L (ξ.smulRight v) = s ξ v) :
    symbolLift s = L := by
  unfold symbolLift
  split
  next h' =>
    ext A
    induction A using rankOne_induction with
    | smulRight ξ v => rw [h'.choose_spec, h]
    | add A B ha hb => rw [map_add, map_add, ha, hb]
  next h' => exact (h' ⟨L, h⟩).elim

theorem symbolLift_zero [FiniteDimensional ℝ E] :
    symbolLift (0 : (E →L[ℝ] ℝ) → V → W) = 0 :=
  symbolLift_eq fun _ _ => rfl

/-- Bilinear repackaging of the symbol. -/
def symbolBilinear (s : (E →L[ℝ] ℝ) → V → W) : (E →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] W :=
  compL ℝ V _ W (symbolLift s) ∘L smulRightL ℝ E V

theorem symbolBilinear_apply_def (s : (E →L[ℝ] ℝ) → V → W) (ξ : E →L[ℝ] ℝ) (v : V) :
    symbolBilinear s ξ v = symbolLift s (ξ.smulRight v) := by rfl

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Apply an operator to the columns of a matrix of sections. The derivative
simply extracts the linear map when the function is linear. -/
def opMap (D : (X → V) → X → W) (g : X → Z →L[ℝ] V) (x : X) : Z →L[ℝ] W :=
  fderiv ℝ (fun z => D (fun y => g y z) x) 0

namespace FirstOrder

variable {P : VectorBundle X V} {Q : VectorBundle X W}
variable {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}
variable (h : FirstOrder P Q D σ)
include h
variable {x : X}

/-! ### Locality and linearity -/

section
variable {u v : X → V}

/-- Locality. -/
theorem congr (hu : P.SmoothSectionAt 1 u x) (heq : u =ᶠ[𝓝 x] v) :
    D u x = D v x := by
  classical
  have hv : P.SmoothSectionAt 1 v x := hu.congr_of_eventuallyEq heq.symm
  let f : X → ℝ := fun y => if u y = v y then 1 else 0
  have fx : f x = 1 := ite_eq_left heq.self_of_nhds
  have hf : SmoothAt 1 f x := by
    refine (smoothAt_const (y := (1:ℝ))).congr_of_eventuallyEq (Filter.EventuallyEq.symm ?_)
    filter_upwards [heq] with y hy
    exact (ite_eq_left hy).symm
  have eq : f • u = f • v := by
    funext y
    by_cases hy : u y = v y <;> simp [f, hy]
  have := congrArg (fun w => D w x) eq
  simpa only [h.leibniz hf hu, h.leibniz hf hv, fx, one_smul,
    heq.self_of_nhds, add_left_inj] using this

theorem zero (x : X) : D 0 x = 0 := by
  have h0 : P.SmoothSectionAt 1 0 x := Bundle.smoothSectionAt_zero
  simpa using h.add h0 h0

theorem neg (hu : P.SmoothSectionAt 1 u x) : D (-u) x = -D u x :=
  eq_neg_of_add_eq_zero_left (by rw [← h.add (u := -u) hu.neg hu, neg_add_cancel, h.zero])

theorem sub (hu : P.SmoothSectionAt 1 u x) (hv : P.SmoothSectionAt 1 v x) :
    D (u - v) x = D u x - D v x := by
  rw [sub_eq_add_neg, h.add (v := -v) hu hv.neg, h.neg hv, sub_eq_add_neg]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → V}
    (hf : ∀ i ∈ s, P.SmoothSectionAt 1 (f i) x) :
    D (∑ i ∈ s, f i) x = ∑ i ∈ s, D (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, P.SmoothSectionAt 1 (f j) x :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add (hf i (by simp)) ?_, ih hs]
    have e : ∑ j ∈ s, f j = (fun y => ∑ j ∈ s, f j y) := funext fun y => Finset.sum_apply _ _ _
    rw [e]
    exact Bundle.smoothSectionAt_sum hs

end

theorem smul {u : X → V} (c : ℝ) (hu : P.SmoothSectionAt 1 u x) :
    D (c • u) x = c • D u x := by
  have eq (d : ℝ) : (fun _ : X => d) • u = d • u := rfl
  have h0 : σ x 0 (u x) = 0 := by
    simpa [eq, diff_const, h.zero] using
      (h.leibniz (f := fun _ => (0:ℝ)) smoothAt_const hu).symm
  simpa only [eq, diff_const, h0, add_zero] using
    h.leibniz (f := fun _ => c) smoothAt_const hu

/-! ### Symbol and `opMap` -/

variable [FiniteDimensional ℝ Z]

theorem opMap_apply_of {g : X → Z →L[ℝ] V} (hg : ∀ z, P.SmoothSectionAt 1 (fun y => g y z) x)
    (z : Z) :
    opMap D g x z = D (fun y => g y z) x := by
  let L : Z →L[ℝ] W := LinearMap.toContinuousLinearMap
    { toFun := fun a => D (fun y => g y a) x
      map_add' := fun a b => by
        simp_rw [map_add]
        exact h.add (hg a) (hg b)
      map_smul' := fun c a => by
        simp_rw [map_smul]
        exact h.smul c (hg a) }
  change fderiv ℝ L 0 z = L z
  rw [L.fderiv]

theorem opMap_apply {g : X → Z →L[ℝ] V}
    (hg : ((1 : VectorBundle X Z).hom P).SmoothSectionAt 1 g x) (z : Z) :
    opMap D g x z = D (fun y => g y z) x :=
  h.opMap_apply_of (fun _ => hg.clm_apply va_one_const) z

variable [RegularModel X ⊤]

omit h in
private theorem exists_test (P : VectorBundle X V) (Q : VectorBundle X W) (x : X) :
    ∃ g : X → (E →L[ℝ] V) →L[ℝ] V,
      (∀ A, P.SmoothSectionAt ⊤ (fun y => g y A) x) ∧
      (∀ {D σ}, FirstOrder P Q D σ → ∀ (ξ : E →L[ℝ] ℝ) v,
        D (fun y => g y (ξ.smulRight v)) x = σ x ξ v) := by
  let p (y : X) := coord x y - coord x x
  have hp : SmoothAt ⊤ p x := (smoothAt_coord_self x).sub smoothAt_const
  have px : p x = 0 := sub_self _
  have dp : diff p x = ContinuousLinearMap.id ℝ E := by
    let L (z : E) := z - coord x x
    have hL : SmoothAt 1 L (coord x x) := smoothAt_id.sub smoothAt_const
    have dL : diff L (coord x x) = ContinuousLinearMap.id ℝ E := by
      rw [diff_selfModel]
      exact ((hasFDerivAt_id ..).sub_const _).fderiv
    rw [show p = L ∘ coord x from rfl, diff_comp hL (smoothAt_coord_self x), dL, diff_coord_self]; rfl
  -- Normalize the frame at x (to work even without `Regular`).
  let e (y : X) : V →L[ℝ] V :=
    (P.frame x y).toContinuousLinearMap ∘L (P.frame x x).symm.toContinuousLinearMap
  have ex (v : V) : e x v = v := (P.frame x x).apply_symm_apply _
  have he {u : X → V} (hu : SmoothAt ⊤ u x) :
      P.SmoothSectionAt ⊤ (fun y => e y (u y)) x := by
    apply Bundle.smoothFrameAt_frame.cle_apply
    exact hu.clm _
  -- Test on linear functions in that frame.
  let g (y : X) : (E →L[ℝ] V) →L[ℝ] V :=
    e y ∘L ContinuousLinearMap.apply ℝ V (p y)
  refine ⟨g, fun A => he (hp.clm A), ?_⟩
  intro D σ h ξ v
  have eq : (fun y => g y (ξ.smulRight v)) = (ξ ∘ p) • (fun y => e y v) :=
    funext fun y => map_smul (e y) (ξ (p y)) v
  have hf : SmoothAt 1 (ξ ∘ p) x := (hp.clm ξ).of_le le_top
  rw [eq, h.leibniz hf ((he smoothAt_const).of_le le_top)]
  rw [diff_functional ξ (hp.of_le le_top), dp, ex]
  simp [px]

/-- At each point, the symbol is determined by the operator on smooth germs. -/
theorem sym_unique {D' σ'} (h' : FirstOrder P Q D' σ')
    (heq : ∀ {u}, P.SmoothSectionAt ⊤ u x → D u x = D' u x) :
    σ x = σ' x := by
  obtain ⟨g,hg,r⟩ := exists_test P Q x
  funext ξ v
  rw [← r h, ← r h']
  exact heq (hg _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- Characterizing equation for the lifted symbol. -/
theorem symbolLift_apply (x : X) (ξ : E →L[ℝ] ℝ) (v : V) :
    symbolLift (σ x) (ξ.smulRight v) = σ x ξ v := by
  obtain ⟨g,hg,r⟩ := exists_test P Q x
  have eq (η : E →L[ℝ] ℝ) (w : V) :
      opMap D g x (η.smulRight w) = σ x η w := by
    rw [h.opMap_apply_of (fun A => (hg A).of_le le_top)]
    exact r h η w
  rw [symbolLift_eq eq, eq]

section
variable (x) (ξ η : E →L[ℝ] ℝ) (v w : V) (r : ℝ)

theorem symbolBilinear_apply : symbolBilinear (σ x) ξ v = σ x ξ v := by
  rw [symbolBilinear_apply_def, h.symbolLift_apply]

theorem sym_zero_left : σ x 0 v = 0 := by
  simp only [← h.symbolBilinear_apply, map_zero, _root_.zero_apply]

theorem sym_add_left : σ x (ξ + η) v = σ x ξ v + σ x η v := by
  simp only [← h.symbolBilinear_apply, map_add, _root_.add_apply]

theorem sym_neg_left : σ x (-ξ) v = -σ x ξ v := by
  simp only [← h.symbolBilinear_apply, map_neg, _root_.neg_apply]

theorem sym_sub_left : σ x (ξ - η) v = σ x ξ v - σ x η v := by
  simp only [← h.symbolBilinear_apply, map_sub, _root_.sub_apply]

theorem sym_smul_left : σ x (r • ξ) v = r • σ x ξ v := by
  simp only [← h.symbolBilinear_apply, map_smul, _root_.smul_apply]

theorem sym_zero_right : σ x ξ 0 = 0 := by
  simp only [← h.symbolBilinear_apply, map_zero]

theorem sym_add_right : σ x ξ (v + w) = σ x ξ v + σ x ξ w := by
  simp only [← h.symbolBilinear_apply, map_add]

theorem sym_neg_right : σ x ξ (-v) = -σ x ξ v := by
  simp only [← h.symbolBilinear_apply, map_neg]

theorem sym_sub_right : σ x ξ (v - w) = σ x ξ v - σ x ξ w := by
  simp only [← h.symbolBilinear_apply, map_sub]

theorem sym_smul_right : σ x ξ (r • v) = r • σ x ξ v := by
  simp only [← h.symbolBilinear_apply, map_smul]

end

/-- Coordinate formula, or matrix-valued Leibniz rule. The field `g` takes
values in matrices of columns in `P`; `w` takes values in vectors. -/
theorem leibniz_clm {g : X → Z →L[ℝ] V} {w : X → Z}
    (hg : ((1 : VectorBundle X Z).hom P).SmoothSectionAt 1 g x) (hw : SmoothAt 1 w x) :
    D (fun y => g y (w y)) x =
      opMap D g x (w x) + symbolLift (σ x) (g x ∘L diff w x) := by
  suffices hs : ∀ L : Z →L[ℝ] Z,
      D (fun y => g y (L (w y))) x =
        opMap D g x (L (w x)) + symbolLift (σ x) (g x ∘L (L ∘L diff w x)) by
    exact hs (ContinuousLinearMap.id ℝ Z)
  have hL (L : Z →L[ℝ] Z) : P.SmoothSectionAt 1 (fun y => g y (L (w y))) x :=
    hg.clm_apply (Bundle.smoothSectionAt_one.mpr (hw.clm L))
  intro L
  induction L using rankOne_induction with
  | add L M il im =>
    have add : (fun y => g y ((L + M) (w y))) =
        (fun y => g y (L (w y))) + (fun y => g y (M (w y))) :=
      funext fun y => map_add (g y) (L (w y)) (M (w y))
    rw [add, h.add (hL L) (hL M), il, im, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, _root_.add_apply,
      map_add, map_add]
    exact add_add_add_comm _ _ _ _
  | smulRight ℓ z =>
    have hG : P.SmoothSectionAt 1 (fun y => g y z) x := hg.clm_apply va_one_const
    have mul : (fun y => g y ((ℓ.smulRight z) (w y))) =
        (ℓ ∘ w) • (fun y => g y z) :=
      funext fun y => map_smul (g y) (ℓ (w y)) z
    have comp : g x ∘L ((ℓ.smulRight z) ∘L diff w x) =
        (ℓ ∘L diff w x).smulRight (g x z) := by
      ext v
      exact map_smul (g x) (ℓ (diff w x v)) z
    rw [mul, h.leibniz (f := ℓ ∘ w) (hw.clm ℓ) hG, diff_functional ℓ hw, comp,
      h.symbolLift_apply, smulRight_apply, map_smul, h.opMap_apply hg]
    rfl

end FirstOrder

end

/-! ### Expression in frames -/

variable {P : VectorBundle X V} {Q : VectorBundle X W}
variable {T : Type*} [TopologicalSpace T] [Space T]
variable {x : X} {s : Set T}

variable [RegularModel X ⊤]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

open ContinuousLinearMap

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace FirstOrderFamilyOn

variable {D : T → (X → V) → X → W} {σ : T → X → (E →L[ℝ] ℝ) → V → W}
variable (h : FirstOrderFamilyOn P Q D σ s)
include h

variable {g : X → Z →L[ℝ] V} {t : T}

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Applying a smooth operator family to a fixed smooth matrix of sections. -/
theorem opMap_smooth_fixed (hP : P.Regular ⊤) (ht : t ∈ s)
    (hg : ((1 : VectorBundle X Z).hom P).SmoothSectionAt ⊤ g x) :
    ((1 : VectorBundle (T × X) Z).hom (Q.pull Prod.snd)).SmoothSectionWithin ⊤
      (fun z => opMap (D z.1) g z.2) (s ×ˢ univ) (t,x) := by
  apply Bundle.smoothSectionWithin_hom_iff.mpr
  intro a
  change (Q.pull Prod.snd).SmoothSectionWithin ⊤ (fun z => opMap (D z.1) g z.2 a) _ _
  refine (h.smooth ht (hg.clm_apply (va_one_const (c := a)))).congr_of_eventuallyEq_of_mem
    (Filter.EventuallyEq.symm ?_) ⟨ht, mem_univ _⟩
  have hsnd : Tendsto Prod.snd (𝓝[s ×ˢ univ] (t,x)) (𝓝 x) :=
    continuous_snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,
    hsnd.eventually (hg.eventually (Bundle.regular_one.hom hP _))] with z hz hgy
  exact ((h.op hz.1).opMap_apply (hgy.of_le le_top) a).symm

theorem symbolLift_diff_smooth (hP : P.Regular ⊤) (ht : t ∈ s)
    (hg : ((1 : VectorBundle X Z).hom P).SmoothSectionAt ⊤ g x) {w : X → Z} (hw : SmoothAt ⊤ w x) :
    (Q.pull Prod.snd).SmoothSectionWithin ⊤
      (fun z => symbolLift (σ z.1 z.2) (g z.2 ∘L diff w z.2)) (s ×ˢ univ) (t,x) := by
  have h₁ := h.smooth ht (hg.clm_apply (Bundle.smoothSectionAt_one.mpr hw))
  have h₂ := (h.opMap_smooth_fixed hP ht hg).clm_apply (Bundle.smoothSectionWithin_one.mpr (hw.comp_smoothWithin smoothWithin_snd))
  refine (h₁.sub h₂).congr_of_eventuallyEq_of_mem (Filter.EventuallyEq.symm ?_) ⟨ht, mem_univ _⟩
  have hsnd : Tendsto Prod.snd (𝓝[s ×ˢ univ] (t,x)) (𝓝 x) :=
    continuous_snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, hsnd.eventually hw.eventually,
    hsnd.eventually (hg.eventually (Bundle.regular_one.hom hP _))] with z hz hwy hgy
  rw [(h.op hz.1).leibniz_clm (hgy.of_le le_top) (hwy.of_le le_top),
    Function.comp_apply, add_sub_cancel_left]

end FirstOrderFamilyOn

namespace FirstOrder

variable {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}
variable (h : FirstOrder P Q D σ)
include h

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem opMap_smooth (hP : P.Regular ⊤) {g : X → Z →L[ℝ] V}
    (hg : ((1 : VectorBundle X Z).hom P).SmoothSectionAt ⊤ g x) :
    ((1 : VectorBundle X Z).hom Q).SmoothSectionAt ⊤ (opMap D g) x := by
  apply va_slice (u := fun _ => opMap D g) _ (mem_univ (0:ℝ))
  exact h.family.opMap_smooth_fixed hP (mem_univ _) hg

theorem symbolLift_diff_smooth (hP : P.Regular ⊤) {g : X → Z →L[ℝ] V}
    (hg : ((1 : VectorBundle X Z).hom P).SmoothSectionAt ⊤ g x) {w : X → Z} (hw : SmoothAt ⊤ w x) :
    Q.SmoothSectionAt ⊤ (fun y => symbolLift (σ y) (g y ∘L diff w y)) x := by
  apply va_slice (u := fun _ y => symbolLift (σ y) (g y ∘L diff w y)) _ (mem_univ (0:ℝ))
  exact h.family.symbolLift_diff_smooth hP (mem_univ _) hg hw

/-- Expression in frames and coordinates, with smooth coefficients.

The frames in source and target are `g` and `k`; used with `φ` a
local chart. -/
theorem frame (hP : P.Regular ⊤)
    (g : X → V ≃L[ℝ] V) (k : X → W ≃L[ℝ] W)
    (x : X) (hg : P.SmoothFrameAt ⊤ g x) (hk : Q.SmoothFrameAt ⊤ k x)
    (φ : X → Z) (hφ : SmoothAt ⊤ φ x) :
    ∃ A : X → (Z →L[ℝ] V) →L[ℝ] W, ∃ B : X → V →L[ℝ] W,
      SmoothAt ⊤ A x ∧ SmoothAt ⊤ B x ∧
      (∀ y (ξ : Z →L[ℝ] ℝ) v,
        σ y (ξ ∘L diff φ y) (g y v) = k y (A y (ξ.smulRight v))) ∧
      (∀ᶠ y in 𝓝 x, ∀ u : Z → V, SmoothAt 1 u (φ y) →
        D (fun p => g p (u (φ p))) y =
          k y (A y (diff u (φ y)) + B y (u (φ y)))) := by
  let e y := (g y).toContinuousLinearMap
  let l y := (k y).symm.toContinuousLinearMap
  have he : ((1 : VectorBundle X V).hom P).SmoothSectionAt ⊤ e x := hg.smoothBundleMapAt.smoothSectionAt
  let A (y : X) : (Z →L[ℝ] V) →L[ℝ] W :=
    l y ∘L symbolLift (σ y) ∘L compL ℝ E V V (e y) ∘L (compL ℝ E Z V).flip (diff φ y)
  let B (y : X) := l y ∘L opMap D e y
  have kA (y : X) (a : Z →L[ℝ] V) :
      k y (A y a) = symbolLift (σ y) (e y ∘L a ∘L diff φ y) :=
    (k y).apply_symm_apply _
  have kB (y : X) (v : V) : k y (B y v) = opMap D e y v :=
    (k y).apply_symm_apply _
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · apply smoothAt_clm_iff.mpr
    intro a
    have hea := he.clm_comp (va_one_hom_const a)
    exact hk.smoothSectionAt_iff.mp (h.symbolLift_diff_smooth hP hea hφ)
  · apply smoothAt_clm_iff.mpr
    intro v
    exact hk.smoothSectionAt_iff.mp ((h.opMap_smooth hP he).clm_apply (va_one_const (c := v)))
  · intro y ξ v
    rw [kA, ← h.symbolLift_apply]
    congr 1
    ext b
    exact (map_smul (e y) (ξ (diff φ y b)) v).symm
  · filter_upwards [he.eventually (Bundle.regular_one.hom hP _), hφ.eventually] with y hey hφy u hu
    rw [map_add, kA, kB, add_comm]
    rw [← diff_comp hu (hφy.of_le le_top)]
    exact h.leibniz_clm (hey.of_le le_top) (hu.comp (hφy.of_le le_top))

end FirstOrder

end Yamabe.Elliptic

end

end

end OAI
