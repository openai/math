module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Small

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

namespace RichMeta
universe u v w

open GermKit
open Transfer.Prog

variable {I : Obj}
variable {α : Type u} {β : Type v} {γ : Type w}

theorem internal_map (f : α → β) {x : I → Hy α} (h : IsInternal x) :
    IsInternal (fun i => Lift.map f (x i)) := by
  obtain ⟨x,rfl⟩ := h
  simp only [Lift.map_eq]
  is_internal

theorem internal_map₂ (f : α → β → γ) {x : I → Hy α} {y : I → Hy β}
    (hx : IsInternal x) (hy : IsInternal y) :
    IsInternal (fun i => Lift.map₂ f (x i) (y i)) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  simp only [Lift.map₂_eq]
  is_internal

@[rich] theorem internal_push (Γ : Type u) (A : Γ → Type v)
    {D : I → Obj} {e : I → Env Γ} {x : ∀ i, D i}
    (he : IsInternal e) (hx : Boxed x) :
    IsInternal (fun i => push Γ A (D i) (e i) (x i)) := by
  rw [push_impl]
  simpa only [pushImpl, Lift.map₂, germEquiv_ibox] using internal_map₂ (pushDyn A) he hx

@[rich] theorem internal_assumeProof (Γ : Type u) (P : Γ → Prop)
    {p : I → Prop} {e : I → Env Γ} {x : ∀ i, p i} (he : IsInternal e) :
    IsInternal (fun i => assumeProof Γ P (p i) (e i) (x i)) := by
  rw [assumeProof_impl]
  exact internal_map (assertDyn P) he

@[rich] theorem internal_readType (Γ : Type u) (F : Γ → Type v)
    {e : I → Env Γ} (he : IsInternal e) :
    IsInternal (fun i => readType Γ F (e i)) := by
  rw [readType_impl]
  exact internal_map (fun γ => Option.elim γ PEmpty F) he

@[rich] theorem predicate_truth {x : I → Hy Prop} (hx : IsInternal x) :
    IsPredicate (fun i => Truth (x i)) := by
  obtain ⟨x,rfl⟩ := hx
  exact ⟨x,fun _ => .rfl⟩

@[rich] theorem predicate_readProp (Γ : Type u) (F : Γ → Prop)
    {e : I → Env Γ} (he : IsInternal e) :
    IsPredicate (fun i => readProp Γ F (e i)) := by
  rw [readProp_impl]
  simp only [readPropImpl,Lift.liftPred_eq]
  exact predicate_truth (internal_map _ he)

@[rich] theorem boxed_read (Γ : Type u) (A : Γ → Type v) (f : ∀ g, A g)
    {e : I → Env Γ} {D : I → Obj} {h : ∀ i, Fits Γ A f (e i) (D i)}
    (he : IsInternal e) :
    Boxed (fun i => read Γ A f (e i) (D i) (h i)) := by
  let g (o : Option Γ) : GermKit.D := o.elim ⟨PUnit,PUnit.unit⟩ (fun x => ⟨_,f x⟩)
  unfold Boxed
  convert internal_map g he using 1
  ext i
  apply (germEquiv _).injective
  rw [germEquiv_ibox, read_impl]
  unfold Transfer.Prog.readImpl
  rw [payload_fromPayload,
    Lift.map, Equiv.apply_symm_apply]
  rfl
