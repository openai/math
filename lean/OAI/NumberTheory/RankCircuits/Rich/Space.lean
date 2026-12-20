module
public import OAI.NumberTheory.RankCircuits.Rich.Petit
import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.RankCircuits.NSA.Scale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

@[internal] def otherSide {I : Obj} (p : IPred I) : IPred I := ★(fun i => ¬p i)

theorem mem_other {I : Obj} {p : IPred I} {i : I} : i ∈ otherSide p ↔ i ∉ p := by standardize; rfl

/-- Splitting a legality problem along two branches. -/
theorem Legal.split {I : Obj} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    (p : IPred I) {x : ∀ i, α i}
    (l : Legal (fun j : ISub p => x (ival j)))
    (r : Legal (fun j : ISub (otherSide p) => x (ival j))) : Legal x := by
  refine legal_fun fun P f hf => ?_
  obtain ⟨f,rfl⟩ := hf.internal
  have aux {p : IPred I} (l : Legal (fun j : ISub p => x (ival j))) (g : P ⟶ᵢ P)
      (h : ∀ j, f (g j) ∈ p) : Plot (fun j => x (f (g j))) := by
    have k := l.map (x := fun j => isub _ (h j)) (by legal)
    exact (congrArg (fun t : P → I => Plot (fun j => x (t j)))
      (show (fun j => ival (isub _ (h j))) = fun j => f (g j) from
       funext fun _ => ival_isub ..)).mp k
  apply plot_locality (icomp p f)
  · intro g h; exact aux l g (by standardize with h; exact h)
  · intro g h; exact aux r g (by standardize with h; exact h)

/-- A plot space for families on arbitrary internal domains (in the
allowed universe). Like the probe plot formalism: closure under internal pullback
and binary internal patching. -/
structure RSpace where
  carrier : Type u
  live : ∀ {I : Obj.{3}}, (I → carrier) → Prop
  pull {I J : Obj.{3}} {x : I → carrier} (f : J → I) :
    live x → IsInternal f → live (fun j => x (f j))
  split {I : Obj.{3}} (p : IPred I) {x : I → carrier} :
    live (fun j : ISub p => x (ival j)) →
    live (fun j : ISub (otherSide p) => x (ival j)) → live x

/-- Specifies testing for rich families (possibly dependent). Like
`Law`, by mapping into a plot space. -/
class RLaw (α : Type u) (U : outParam RSpace.{v}) where
  mark : α → U.carrier

/-- Qualified for large-domain methods: legal + passes large plots.
The latter is an additional condition (which could still be weaker
than having a single internal representative in a token presentation).
In important examples it's automatic if petit, under mild conditions;
we'd rather not impose that axiomatically. -/
structure Richly {I : Obj.{3}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {U : RSpace} [∀ i, RLaw (α i) U] (x : ∀ i, α i) : Prop where
  legal : Legal x
  live : U.live (fun i => RLaw.mark (x i))

section
variable {I J : Obj.{3}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {U : RSpace} [∀ i, RLaw (α i) U] {x : ∀ i, α i}

theorem Richly.pull (h : Richly x) (f : J → I) (hf : IsInternal f := by is_internal) :
    Richly (fun j => x (f j)) := by
  refine ⟨legal_fun fun _ _ _ => h.legal.map ?_, U.pull f h.live hf⟩
  obtain ⟨_,rfl⟩ := hf
  legal

theorem Richly.split (p : IPred I)
    (l : Richly (fun j : ISub p => x (ival j)))
    (r : Richly (fun j : ISub (otherSide p) => x (ival j))) : Richly x :=
  ⟨.split p l.legal r.legal,U.split p l.live r.live⟩

end

@[implicit_reducible] def RLaw.pull {α : Type u} {β : Type v} {U : RSpace}
    [RLaw β U] (f : α → β) : RLaw α U :=
  ⟨fun x => RLaw.mark (f x)⟩

instance {α : Type u} {U : RSpace} [RLaw α U] (p : α → Prop) :
    RLaw (Subtype p) U := RLaw.pull Subtype.val

end OAI.NumberTheory.RankCircuits.NSA

namespace OAI.NumberTheory.RankCircuits.NSA
universe u

theorem OnKernel.split {I : Obj} {R : I → I → Prop} (p : IPred I)
    (l : OnKernel (fun i j : ISub p => R (ival i) (ival j)))
    (r : OnKernel (fun i j : ISub (otherSide p) => R (ival i) (ival j))) :
    OnKernel R := by
  obtain ⟨P,f,h⟩ := l; obtain ⟨Q,g,k⟩ := r
  let S : Obj := ★[A := P.obj, B := Q.obj](A ⊕ B)
  have hp : HFinite P := Testable.finite
  have hq : HFinite Q := Testable.finite
  have : HFinite S := by unfold S; standardize with hp hq; infer_instance
  have : Testable S := by
    have : (hcard S : ℝˢ) = (hcard P : ℝˢ) + hcard Q := by
      unfold S; standardize with hp hq; simp
    rw [testable_iff_card,this]; trop only [testable_card P,testable_card Q]
  obtain ⟨t,e⟩ : ∃ t : I ⟶ᵢ S, ∀ i j, t i = t j →
      (∃ a b, ival a = i ∧ ival b = j ∧ f a = f b) ∨
      (∃ a b, ival a = i ∧ ival b = j ∧ g a = g b) := by
    unfold S; standardize
    classical
    refine ⟨fun i => if m : p i then .inl (f ⟨i,m⟩) else .inr (g ⟨i,m⟩), fun i j => ?_⟩
    dsimp; split_ifs
    · exact fun e => .inl ⟨_,_,rfl,rfl,Sum.inl.inj e⟩
    · simp
    · simp
    · exact fun e => .inr ⟨_,_,rfl,rfl,Sum.inr.inj e⟩
  refine ⟨⟨S,this⟩,t,fun i j z => ?_⟩

  rcases e i j z with ⟨a,b,rfl,rfl,m⟩|⟨a,b,rfl,rfl,m⟩
  · exact h _ _ m
  · exact k _ _ m

theorem Petit.split {I : Obj} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    (p : IPred I) {x : ∀ i, α i}
    (l : Petit (fun j : ISub p => x (ival j)))
    (r : Petit (fun j : ISub (otherSide p) => x (ival j))) : Petit x :=
  ⟨.split p l.legal r.legal,.split p l.small r.small⟩

end OAI.NumberTheory.RankCircuits.NSA
