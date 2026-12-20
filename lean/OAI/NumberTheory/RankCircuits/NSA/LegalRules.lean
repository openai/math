/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Sequences
public import OAI.NumberTheory.RankCircuits.NSA.LegalTactic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Basic legality rules

Including all the primitives used for the internal language.
-/

open GermKit

theorem germEquiv_ibox {A : Obj.{u}} (x : A) :
    germEquiv _ (ibox x) = payload x := by
  obtain ⟨j,a,h⟩ := exists_rep_hy A
  obtain ⟨r,y,hy⟩ := h.exists_rep x
  clear h
  have ht : Rep r.stage A (fun i => a (r i)) := hy.type
  rw [hy]
  have : Rep r.stage (ibox x) (fun i => D.mk _ (y i)) := by transfer_rep
  exact rep_hy.mp this

namespace Lift

variable {α : Type u} {β : Type v} {γ : Type w}

def map (f : α → β) (x : Hy α) : Hy β :=
  (germEquiv _).symm (G.map f (germEquiv _ x))

def map₂ (f : α → β → γ) (x : Hy α) (y : Hy β) : Hy γ :=
  (germEquiv _).symm (G.map₂ f (germEquiv _ x) (germEquiv _ y))


theorem map_eq (f : α → β) (x : Hy α) :
    map f x = ★(f x) := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  apply (germEquiv _).injective
  have r : Rep j ★(f x) (fun i => f (a i)) := by transfer_rep
  rw [rep_hy.mp r, map, Equiv.apply_symm_apply, rep_hy.mp h]
  rfl

theorem map₂_eq (f : α → β → γ) (x : Hy α) (y : Hy β) :
    map₂ f x y = ★(f x y) := by
  obtain ⟨j,a,b,h,h'⟩ := pair_rep_hy x y
  apply (germEquiv _).injective
  have r : Rep j ★(f x y) (fun i => f (a i) (b i)) := by transfer_rep
  rw [rep_hy.mp r, map₂, Equiv.apply_symm_apply, rep_hy.mp h, rep_hy.mp h']
  rfl

theorem plot_map (f : α → β) {I : Probe} {x : I → Hy α} (hx : Plot x) :
    Plot (fun i => map f (x i)) := by
  obtain ⟨x,rfl⟩ := hx.internal
  apply (plot_internal _).mpr
  refine ⟨★(fun i => f (x i)),funext fun i => ?_⟩
  rw [map_eq]
  standardize
  rfl


theorem plot_map₂ (f : α → β → γ) {I : Probe} {x : I → Hy α} {y : I → Hy β}
    (hx : Plot x) (hy : Plot y) :
    Plot (fun i => map₂ f (x i) (y i)) := by
  obtain ⟨x,rfl⟩ := hx.internal
  obtain ⟨y,rfl⟩ := hy.internal
  apply (plot_internal _).mpr
  refine ⟨★(fun i => f (x i) (y i)),funext fun i => ?_⟩
  rw [map₂_eq]
  standardize
  rfl

theorem liftPred_eq (p : α → Prop) (x : Hy α) :
    Germ.LiftPred p (germEquiv _ x).1 = Truth (map p x) := by
  rw [map_eq]
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  rw [rep_hy.mp h]
  apply propext
  symm
  change Transfer.Tr j _ (fun i => p (a i))
  transfer_rep

end Lift

namespace Transfer.Prog

variable {I : Probe}

@[legal] theorem plot_push (Γ : Type u) (α : Γ → Type v)
    {A : I → Obj} {e : I → Env Γ} {x : ∀ i, A i} (he : Plot e) (hx : Plot x) :
    Plot (fun i => push Γ α (A i) (e i) (x i)) := by
  rw [push_impl]
  simpa only [pushImpl, Lift.map₂, germEquiv_ibox] using
    Lift.plot_map₂ (pushDyn α) he (plot_ibox hx)


@[legal] theorem plot_assumeProof (Γ : Type u) (P : Γ → Prop)
    {p : I → Prop} {e : I → Env Γ} {x : ∀ i, p i} (he : Plot e) :
    Plot (fun i => assumeProof Γ P (p i) (e i) (x i)) := by
  rw [assumeProof_impl]
  exact Lift.plot_map (assertDyn P) he

@[legal] theorem plot_readType (Γ : Type u) (F : Γ → Type v)
    {e : I → Env Γ} (he : Plot e) :
    Plot (fun i => readType Γ F (e i)) := by
  rw [readType_impl]
  exact Lift.plot_map (fun γ => Option.elim γ PEmpty F) he

@[legal] theorem plot_readProp (Γ : Type u) (F : Γ → Prop)
    {e : I → Env Γ} (he : Plot e) :
    Plot (fun i => readProp Γ F (e i)) := by
  rw [readProp_impl]
  simp only [readPropImpl,Lift.liftPred_eq]
  exact legal_truth.map (Lift.plot_map _ he)

@[legal] theorem plot_read (Γ : Type u) (α : Γ → Type v) (f : ∀ γ, α γ)
    {e : I → Env Γ} {A : I → Obj} {h : ∀ i, Fits Γ α f (e i) (A i)} (he : Plot e) :
    Plot (fun i => read Γ α f (e i) (A i) (h i)) := by
  let g (o : Option Γ) : D := o.elim ⟨PUnit,PUnit.unit⟩ (fun γ => ⟨_,f γ⟩)
  change IsInternal (fun i => ibox (read Γ α f (e i) (A i) (h i)))
  convert (Lift.plot_map g he).internal using 1
  ext i


  apply (germEquiv _).injective
  rw [germEquiv_ibox, read_impl, readImpl, payload_fromPayload,
    Lift.map,Equiv.apply_symm_apply]
  rfl

end Transfer.Prog

attribute [legal] legal_truth legal_std_prop plot_ibox

@[legal high] theorem legal_ieval_const {A : Obj.{u}} {B : Obj.{v}} (f : A ⟶ᵢ B) :
    Legal (ieval f) :=
  (isInternal_arr f).legal

@[legal] theorem legal_ieval :
    Legal (fun (A : Obj.{u}) (B : Obj.{v}) => @ieval A B) := by
  unfold ieval
  legal


/-! ### Basic external syntax -/

section
variable {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]

@[legal] theorem plot_ite {c : I → Prop} [∀ i, Decidable (c i)]
    {x y : ∀ i, α i} (hc : Plot c) (hx : Plot x) (hy : Plot y) :
    Plot (fun i => if c i then x i else y i) := by
  obtain ⟨p,hp⟩ := (plot_prop _).mp hc
  exact S.patch p hx hy
    (fun i h => congrArg Law.code (ite_eq_left ((hp i).mpr h)))
    (fun i h => congrArg Law.code (ite_eq_right (mt (hp i).mp h)))

@[legal] theorem plot_dite {c : I → Prop} [∀ i, Decidable (c i)]
    {x : ∀ i, c i → α i} {y : ∀ i, ¬ c i → α i}
    (hc : Plot c) (hx : Plot x) (hy : Plot y) :
    Plot (fun i => if h : c i then x i h else y i h) := by
  obtain ⟨p,hp⟩ := (plot_prop _).mp hc
  apply plot_locality p
  · intro r hr
    let h i := (hp _).mpr (hr i)
    simpa only [dite_eq_left (h _)] using (hx.reindex r).app (plot_proof h)
  · intro r hr
    let h i := mt (hp _).mp (hr i)
    simpa only [dite_eq_right (h _)] using (hy.reindex r).app (plot_proof h)

end


section
variable {I : Probe} {α : I → Type u} {β : I → Type v}
  {S : Space} {T : Space} [∀ i, Law (α i) S] [∀ i, Law (β i) T]

@[legal] theorem plot_pair {x : ∀ i, α i} {y : ∀ i, β i}
    (hx : Plot x) (hy : Plot y) : Plot (fun i => (x i, y i)) :=
  ⟨hx,hy⟩

@[legal] theorem plot_fst {x : ∀ i, α i × β i}
    (h : Plot x) : Plot (fun i => (x i).1) := h.1

@[legal] theorem plot_snd {x : ∀ i, α i × β i}
    (h : Plot x) : Plot (fun i => (x i).2) := h.2

variable {γ : ∀ i, α i → Type v} [∀ i a, Law (γ i a) T]

@[legal] theorem plot_sigma_mk {x : ∀ i, α i} {y : ∀ i, γ i (x i)}
    (hx : Plot x) (hy : Plot y) :
    Plot (fun i => (⟨x i,y i⟩ : Sigma (γ i))) := ⟨hx,hy⟩

@[legal] theorem plot_sigma_fst {x : ∀ i, Sigma (γ i)}
    (h : Plot x) : Plot (fun i => (x i).1) := h.1

@[legal] theorem plot_sigma_snd {x : ∀ i, Sigma (γ i)}
    (h : Plot x) : Plot (fun i => (x i).2) := h.2

end


section
variable {I : Probe} {α : I → Sort u} {S : Space} [∀ i, Law (α i) S]
variable {p : ∀ i, α i → Prop}

@[legal] theorem plot_subtype_mk {x : ∀ i, α i} {h : ∀ i, p i (x i)}
    (hx : Plot x) :
    Plot (fun i => (⟨x i,h i⟩ : Subtype (p i))) := hx

@[legal] theorem plot_val {x : ∀ i, Subtype (p i)}
    (hx : Plot x) : Plot (fun i => (x i).val) := hx

end

theorem legal_prop_cases {α : Type u} {S : Space} [Law α S] {f : Prop → α}
    (ht : Legal (f True)) (hf : Legal (f False)) : Legal f := by
  classical
  apply legal_fun
  intro I p hp
  have eq : (fun i => f (p i)) = fun i => if p i then f True else f False := by
    funext i
    by_cases h : p i <;> simp [h]
  rw [eq]
  exact plot_ite hp ht.plot hf.plot

theorem legal_truth_unary (f : Prop → Prop) : Legal f :=
  legal_prop_cases (legal_all _) (legal_all _)

theorem legal_truth_binary (f : Prop → Prop → Prop) : Legal f :=
  legal_prop_cases (legal_truth_unary _) (legal_truth_unary _)


@[legal] theorem legal_and : Legal And := legal_truth_binary _
@[legal] theorem legal_or : Legal Or := legal_truth_binary _
@[legal] theorem legal_not : Legal Not := legal_truth_unary _
@[legal] theorem legal_iff : Legal Iff := legal_truth_binary _
@[legal] theorem legal_fact : Legal Fact := legal_truth_unary _
@[legal] theorem legal_prop_eq : Legal (@Eq Prop) := legal_truth_binary _

@[legal] theorem legal_forall_proof :
    Legal (fun (p : Prop) (q : p → Prop) => ∀ h, q h) := by
  legal_intro I p hp q hq
  classical
  have eq : (fun i => ∀ h, q i h) = fun i => if h : p i then q i h else True := by
    funext i
    split
    · exact propext (forall_prop_of_true _)
    · rename_i h; simp [h]
  rw [eq]
  legal


@[legal] theorem legal_internal_eq :
    Legal (fun (A : Obj) (x y : A) => x = y) := by
  have e : (fun (A : Obj) (x y : A) => x = y) =
      fun (A : Obj) (x y : A) => ★(x = y) := by
    funext A x y
    apply propext
    standardize
    rfl
  rw [e]
  legal

@[legal] theorem legal_internal_nonempty :
    Legal (fun A : Obj => Nonempty A) := by
  have e : (fun A : Obj => Nonempty A) =
      fun A : Obj => ★(Nonempty A) := by
    funext A
    apply propext
    standardize
    rfl
  rw [e]
  legal

end OAI.NumberTheory.RankCircuits.NSA
