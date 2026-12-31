module

public import OAI.NumberTheory.Langlands.Tensor.Format
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Logic.Small.Basic

/-!
# Prices

`Price X K` is the raw data of a function on placed tensors. Its input is a format
and a finite array of scalars. Built in: invariance under padding with zero
entries, including all permutations of coordinates respecting agreement at
each site.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X Y K L α β : Type} [Zero K]

/-- A padding (including permutations). -/
public structure Pads (A : Format X α) (t : α → K) (B : Format X β) (u : β → K)
    (f : α → β) : Prop where
  fmt : ∀ x a b, B.eqAt x (f a) (f b) ↔ A.eqAt x a b
  coeff : ∀ a, u (f a) = t a
  zero : ∀ b ∉ Set.range f, u b = 0

public theorem Pads.injective {A : Format X α} {t : α → K} {B : Format X β} {u f}
    (h : Pads A t B u f) : Function.Injective f := by
  intro a b e
  exact A.sep (fun x => (h.fmt x _ _).mp (e ▸ B.eqAt_refl x _))

structure Row (X K : Type) where
  {idx : Type}
  [finite : Finite idx]
  fmt : Format X idx
  val : idx → K

def Row.rel (a b : Row X K) : Prop := ∃ f, Pads a.fmt a.val b.fmt b.val f

private abbrev Big (X K : Type) [Zero K] := Quot (@Row.rel X K _)

local instance : Small.{0} (Big X K) := by
  let q : (Σ n, Format X (Fin n) × (Fin n → K)) → Big X K :=
    fun d => Quot.mk _ (.mk d.2.1 d.2.2)
  apply small_of_surjective (f := q)
  intro r
  induction r using Quot.ind with
  | _ r =>
    let := r.finite
    let := Fintype.ofFinite r.idx
    let e := (Fintype.equivFin r.idx).symm
    refine ⟨⟨_, r.fmt.pull e.toEmbedding, r.val ∘ e⟩, ?_⟩
    apply Quot.sound
    exact ⟨e, fun _ _ _ => Iff.rfl, fun _ => rfl,
      fun b h => (h (e.surjective b)).elim⟩

/-- A placed tensor up to padding. -/
public def Test (X K : Type) [Zero K] : Type := Shrink.{0} (Big X K)

/-- Read a sparse placed array. -/
public def Test.mk [Finite α] (A : Format X α) (t : α → K) : Test X K :=
  equivShrink.{0} (Big X K) (Quot.mk _ (.mk A t))

public theorem Test.pad [Finite α] [Finite β] {A : Format X α} {t : α → K}
    {B : Format X β} {u} (f : α → β) (h : Pads A t B u f) :
    Test.mk A t = Test.mk B u :=
  congrArg _ (Quot.sound ⟨f, h⟩)

public theorem Test.ind {motive : Test X K → Prop}
    (h : ∀ {α : Type} [Finite α] (A : Format X α) (t : α → K), motive (Test.mk A t)) :
    ∀ x, motive x := by
  intro x
  obtain ⟨q, rfl⟩ := (equivShrink.{0} (Big X K)).surjective x
  induction q using Quot.ind with
  | _ r => exact @h r.idx r.finite r.fmt r.val

section Lift

universe u
variable {Z : Sort u}
  (p : ∀ {α : Type} [Finite α], Format X α → (α → K) → Z)
  (hp : ∀ {α β} [Finite α] [Finite β] {A t B v} (f : α → β),
    Pads A t B v f → p A t = p B v)

/-- Descend a padding-invariant function on finite arrays. -/
public def Test.lift (p : ∀ {α : Type} [Finite α], Format X α → (α → K) → Z)
    (hp : ∀ {α β} [Finite α] [Finite β] {A t B v} (f : α → β),
      Pads A t B v f → p A t = p B v) (x : Test X K) : Z :=
  Quot.lift (fun (r : Row X K) => @p _ r.finite r.fmt r.val)
    (fun a b h => h.elim (fun f hf => @hp _ _ a.finite b.finite _ _ _ _ f hf))
    ((equivShrink.{0} (Big X K)).symm x)

public theorem Test.lift_mk [Finite α] (A : Format X α) (t : α → K) :
    Test.lift @p @hp (Test.mk A t) = p A t := by
  unfold Test.lift Test.mk
  rw [Equiv.symm_apply_apply]

end Lift

@[expose] public section

/-- Raw price. -/
def Price (X K : Type) [Zero K] : Type := Test X K → WithBot ℝ

namespace Price

/-- Price of a finite array. -/
def eval (p : Price X K) {α : Type} [Finite α]
    (A : Format X α) (t : α → K) : WithBot ℝ := p (Test.mk A t)

theorem eval_pad (p : Price X K) [Finite α] [Finite β]
    {A : Format X α} {t : α → K} {B : Format X β} {u}
    (f : α → β)
    (fmt : ∀ x a b, B.eqAt x (f a) (f b) ↔ A.eqAt x a b)
    (coeff : ∀ a, u (f a) = t a)
    (zero : ∀ b ∉ Set.range f, u b = 0) :
    p.eval A t = p.eval B u :=
  congrArg p (Test.pad f ⟨fmt, coeff, zero⟩)

theorem eval_equiv (p : Price X K) [Finite α] [Finite β]
    {A : Format X α} {t : α → K} {B : Format X β} {u}
    (e : α ≃ β)
    (fmt : ∀ x a b, B.eqAt x (e a) (e b) ↔ A.eqAt x a b)
    (coeff : ∀ a, u (e a) = t a) :
    p.eval A t = p.eval B u :=
  p.eval_pad e fmt coeff (fun b h => (h (e.surjective b)).elim)

@[ext]
theorem ext {p q : Price X K}
    (h : ∀ {α : Type} [Finite α] (A : Format X α) (t : α → K),
      p.eval A t = q.eval A t) : p = q := by
  funext x
  induction x using Test.ind with
  | _ A t => exact h A t

end Price
end
end OAI.NumberTheory.Langlands.Tensor
