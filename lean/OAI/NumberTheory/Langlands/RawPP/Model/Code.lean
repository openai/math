module

public import OAI.NumberTheory.Langlands.RawPP.Box
public import OAI.NumberTheory.Langlands.CutsModel
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Interpreting a subquotient

A `Code` fixes elements of the represented group hi/lo by a relation with
representatives. This lets us vary choices without transporting through many
explicit isomorphisms.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Model

universe u

variable {C : Ac.{u}} {S : RawPP C} {X : C}

/-- Code for a subquotient. `rep x u` means `x` represents `u`. -/
structure Code (M : Model.{u,u} S) (A : S.Box X) where
  El : Type u
  [group : AddCommGroup El]
  rep : M.El X → El → Prop
  dom (x) : M.mem A.hi x ↔ ∃ u, rep x u
  ker (x) : M.mem A.lo x ↔ rep x 0
  surj (u) : ∃ x, rep x u
  unique {x u v} : rep x u → rep x v → u = v
  sub {x y u v} : rep x u → rep y v → rep (x-y) (u-v)

attribute [instance] Code.group

namespace Code

variable {M : Model.{u,u} S} {A : S.Box X} (E : M.Code A)
  {x y : M.El X} {u v : E.El}

theorem zero : E.rep 0 0 := (E.ker 0).mp (M.zero_mem _)

theorem hi (h : E.rep x u) : M.mem A.hi x := (E.dom x).mpr ⟨_,h⟩

theorem neg (h : E.rep x u) : E.rep (-x) (-u) := by
  simpa using E.sub E.zero h

theorem add (h : E.rep x u) (k : E.rep y v) : E.rep (x+y) (u+v) := by
  simpa using E.sub h (E.neg k)

theorem sub_lo_iff (h : E.rep x u) : M.mem A.lo (x-y) ↔ E.rep y u := by
  rw [E.ker]
  exact ⟨fun k => by simpa using E.sub h k, fun k => by simpa using E.sub h k⟩

end Code

variable (M : Model.{u,u} S)

/-- Canonical code for a whole wire. -/
@[instance_reducible] def wholeCode (X : C) : M.Code (S.whole X) where
  El := M.El X
  rep := (· = ·)
  dom _ := by simp [whole]
  ker _ := M.mem_bot _
  surj u := ⟨u, rfl⟩
  unique e e' := e.symm.trans e'
  sub := by rintro _ _ _ _ rfl rfl; rfl

variable (A : S.Box X)

theorem exists_code : Nonempty (M.Code A) := by
  let U := M.subgroup A.hi
  let K := (M.subgroup A.lo).comap U.subtype
  let q := QuotientAddGroup.mk' K
  have hz (a : U) : q a = 0 ↔ M.mem A.lo a :=
    QuotientAddGroup.eq_zero_iff _
  refine ⟨{
    El := U ⧸ K
    rep := fun x u => ∃ a : U, a.1 = x ∧ q a = u
    dom := ?_
    ker := ?_
    surj := ?_
    unique := ?_
    sub := ?_
  }⟩
  · intro x
    refine ⟨fun h => ⟨_,⟨x,h⟩,rfl,rfl⟩, ?_⟩
    rintro ⟨_,a,rfl,_⟩
    exact a.property
  · intro x
    refine ⟨fun h => ⟨⟨x,M.mono A.le h⟩,rfl,(hz _).mpr h⟩, ?_⟩
    rintro ⟨a,rfl,h⟩
    exact (hz a).mp h
  · intro u
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective K u
    exact ⟨_,a,rfl,rfl⟩
  · rintro _ _ _ ⟨a,rfl,rfl⟩ ⟨b,e,rfl⟩
    exact congrArg q (Subtype.ext e.symm)
  · rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    exact ⟨a-b,rfl,q.map_sub ..⟩

noncomputable def code : M.Code A := Classical.choice (M.exists_code A)

end OAI.NumberTheory.Langlands.RawPP.Model
