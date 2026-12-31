module

public import OAI.NumberTheory.Langlands.Law.Swap.Recover
public import OAI.NumberTheory.Langlands.Ctx.Placement

/-! # Permutations moving one doubled slot -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open Ctx

abbrev rack : Word := (slot false).pair (slot true)

def rackPosts : Posts rack
  | false => .inl ..
  | true => .inr ..

def rackIn {T : Word} (e : Emb rack T) : Posts T :=
  fun s => (rackPosts s).trans e

variable {s : Bool} {T R : Word} {e f : Emb (slot s) T}

/-- A permutation moving e to f and fixing everything outside. -/
structure Shuttle (e f : Emb (slot s) T) where
  perm : Iso T T
  move : e.trans perm.emb = f
  rest : ∀ i, (∀ j, i ≠ e j) → (∀ j, i ≠ f j) → perm i = i

namespace Shuttle

theorem make (d : e.Disjoint f) : Nonempty (Shuttle e f) := by
  let u (b : Bool) := if b then f else e
  have spaced : Spaced u := by
    rintro (_|_) (_|_) h
    exacts [False.elim (h rfl), d, d.symm, False.elim (h rfl)]
  obtain ⟨p,m,r⟩ := spaced.extend (f := fun b => u (!b))
    (fun _ _ h => spaced _ _ (by simpa using h)) (fun _ _ => ⟨_,_,rfl⟩)
  exact ⟨⟨p,m false,fun i a b => r i (by rintro (_|_); exacts [a,b])⟩⟩

variable (σ : Shuttle e f)

theorem fixed (i) (h : T.lab i = Label.seed) : σ.perm i = i := by
  have n (p : Emb (slot s) T) : ∀ j, i ≠ p j := by
    rintro j rfl
    rw [p.lab] at h
    rcases j with _ | _ <;> cases h
  exact σ.rest i (n e) (n f)

theorem keeps (p : Emb R T) (a : p.Disjoint e) (b : p.Disjoint f) :
    p.trans σ.perm.emb = p := Emb.ext fun i => σ.rest _ (a i) (b i)

end Shuttle

variable {A : Ac.{0}} [Tensor A] [Abel A] {ι : Type} {H : Bool → A}
  {op : ∀ s, ι → Mor (H s) (H s)} (K : Kit op)

namespace Shuttle

open CategoryTheory.Langlands

variable (σ : Shuttle e f)

noncomputable def drive : IsoA (K.obj T) (K.obj T) := σ.perm.coh K.label

theorem drive_port :
    (K.seat e).trans (Port.ofIso (σ.drive K)) = K.seat f := by
  rw [drive,Kit.seat,Emb.port_action,σ.move]

theorem writes [QLinear A] [TensorExact A] {S : Syntax (K.obj T)} (h : K.Allows S) :
    S.writes (σ.drive K).hom := h.perm _ σ.fixed

end Shuttle

theorem Kit.len_rack [Measured A] [TensorMeasured A] :
    len A (K.obj rack) = len A (double H false) * len A (double H true) :=
  len_tObj _ _

end OAI.NumberTheory.Langlands.Law.Swap
