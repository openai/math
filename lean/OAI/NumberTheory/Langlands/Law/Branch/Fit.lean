module

public import OAI.NumberTheory.Langlands.Law.Branch.Layout
public import OAI.NumberTheory.Langlands.Ctx.Placement

/-! # Fit layouts on tensor words -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Branch

open Ctx
open scoped Ac

variable {A : Ac.{0}} [Tensor A]
  {α I Y : Type} {ε : α}

/-- Slot labels on a specific object. -/
structure Labeling (ε : α) (H : A) where
  op : α → Mor H H
  unit : op ε = aid H

abbrev Labeling.chip {H : A} (x : Labeling ε H) : Chip A ε :=
  ⟨H,x.op,x.unit⟩

section
variable {β : Type*} {T P : Ctx β} (L : β → A)
  {C : Y → Ctx β}

def fit
    (x : ∀ y, Labeling ε ((C y).eval L))
    (p : Emb P T)
    (e : ∀ i : Y × I, Emb (C i.1) T)
    (hp : ∀ i, p.Disjoint (e i))
    (he : Spaced e) :
    Layout I (fun y => (x y).chip) (P.eval L) (T.eval L) where
  seed := p.port L
  slot y i := (e (y,i)).port L
  isolate y i := by
    obtain ⟨_,r,h,g⟩ := (e (y,i)).exists_rest
    exact ⟨_,_,h.apart L,
      (g _ _ (hp _).symm).through L,
      fun z j ne => (g _ _ (he _ (z,j) (Ne.symm ne))).through L⟩
  move u := by
    let f (i : Y × I) := e (i.1, u i.2)
    have hf : Spaced f := by
      rintro ⟨_,_⟩ ⟨_,_⟩ ne; exact he _ _ (by simpa using ne)
    obtain ⟨g,move,rest⟩ := he.extend hf (fun i a => ⟨_,_,rfl⟩)
    refine ⟨g.coh L, ?_, fun y i => ?_⟩
    · rw [Emb.port_action, show p.trans g.emb = p from
        Emb.ext fun a => rest _ (fun i j => hp i a j)]
    · rw [Emb.port_action, move]

end

variable [Abel A] [Measured A] [TensorMeasured A] [Finite I]

theorem layout_exists [Finite Y] (x : Y → Chip A ε) (P : A)
    (hx : ∀ y, 0 < len A (x y).obj) (hp : 0 < len A P) :
    ∃ X : A, 0 < len A X ∧ Nonempty (Layout I x P X) := by
  let L := id (α := A.Obj)
  let C (y) := Ctx.leaf (x y).obj
  obtain ⟨T,pos,e,d⟩ := Spaced.assemble (fun i : Y × I => C i.1) L
    (fun i => hx i.1)
  let lab (y) : Labeling ε ((C y).eval L) := ⟨(x y).op,(x y).unit⟩
  refine ⟨P ⊗ₒ T.eval L, by rw [len_tObj]; exact mul_pos hp pos,
    ⟨fit L lab (.inl (.leaf P) T)
      (fun i => (e i).trans (.inr ..))
      (fun i _ _ => Sum.inl_ne_inr)
      (fun i j h => (d i j h).trans _)⟩⟩

theorem flock_exists (H : A) (hp : 0 < len A H) :
    ∃ X, 0 < len A X ∧ ∃ t : I → Port H X, Flock t := by
  let x (_ : Unit) : Chip A () := ⟨H,fun _ => aid H,rfl⟩
  obtain ⟨X,p,⟨L⟩⟩ := layout_exists (I := I) x H (fun _ => hp) hp
  refine ⟨X,p,L.slot (),?_,?_⟩
  · intro i
    obtain ⟨R,q,a,-,g⟩ := L.isolate () i
    exact ⟨R,q,a, fun j hj => g () j (by simpa)⟩
  · intro u
    obtain ⟨e,-,h⟩ := L.move u
    exact ⟨e,h ()⟩

end OAI.NumberTheory.Langlands.Law.Branch

