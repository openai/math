module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffSpace
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic
public import OAI.NumberTheory.Transcendence.Geo.SA.Points
import OAI.NumberTheory.Transcendence.Eff.VectorSparse

/-! # Enumeration of semialgebraic maps

For spaces with presentations (`saData`), we can enumerate the maps
and points. These are all semialgebraic maps and points (over
real algebraic numbers); no restriction to a computable subset.

This is the basic tool for searches, using the decision procedure to
check desired properties. E.g., to find a point of a nonempty space.

For notation and tactics see `EffSpace`, `EffBasic`, `Eff.Tactic`.

At this point everything uses just the nodes `ESABase` for primitive
closure and `SA.QE` for existence of definable points.
We can bundle them for convenience.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Geo

class ESATheory : Prop extends ESABase, SA.QE

theorem ESATheory.assemblyStep [ESABase] [SA.QE] : ESATheory := { }

theorem enum_dnf :
    Can (ALL (V : Type) [ERep V], enumerate V ⟶ₑ enumerate (DNF V)) := by
  eff_intro' V
  eff_have : enumerate (MvPolynomial V ℤ)
  · eff_enum AddMonoidAlgebra.ofCoeff
    · exact fun p => ⟨p.coeff,rfl⟩
    · eff
    · eff_intro x
      eff_change getE x
      eff
  unfold DNF
  eff

namespace esa
open SACode

variable [ESABase]


/-- Any formula on queries gives an effective predicate. -/
@[effect] theorem raw_eval :
    Can (ECODE X, INPUT d : DNF (vars X), esa (fun x : X => d.eval (eval x))) := by
  eff_intro' X d
  eff_apply ESABase.of_raw
  eff_use d
  · eff
  · exact fun _ => Iff.rfl

theorem enum_pred_of_vars :
    Can (ESA X, enumerate (vars X) ⟶ₑ enumerate (SAMap X Prop)) := by
  eff_intro' X
  eff_have := enum_dnf (vars X)
  · eff
  eff_enum_rel fun d : DNF (vars X) => fun p => ∀ x : X, d.eval (eval x) ↔ p x
  · intro d
    have : Eff d := Can.of_enumerate (by eff_nested; eff) d
    exact ⟨⟨fun x => d.eval (eval x), by esa_sa⟩, fun _ => Iff.rfl⟩
  · intro p
    have := eff_samap (by eff_nested; eff) (by eff) p
    have : Can (eraw p) := by
      eff_apply ESABase.raw
      esa_eff
    obtain ⟨d,hd,_⟩ := can_eFind_iff.mp this
    exact ⟨d,hd⟩
  · eff
  · eff_intro' d p h
    eff_rep
    eff_apply ESABase.of_raw
    eff_use d
    · eff
    · exact h


theorem enum_pred :
    Can (ESA X, enumerate (SAMap X Prop)) := by
  eff_intro' X +hx
  eff_obtain c := hx
  eff_enum fun p : SAMap c.carrier Prop => ⟨fun x => p (c.equiv x), by sadef⟩
  · intro q
    refine ⟨⟨fun y => q (c.equiv.symm y), by sadef⟩, ?_⟩
    ext x
    exact iff_of_eq (congrArg q (c.equiv.symm_apply_apply x))
  · eff_apply enum_pred_of_vars
    · esa_eff
    · eff_change enumerate (Σ _ : Fin c.n, Unit)
      eff
  · esa_eff

@[effect] theorem enum_map :
    Can (ESA X Y, enumerate (SAMap X Y)) := by
  eff_intro' X +hx Y +hy
  have := hy.can.saObject
  eff_enum_rel fun p : {p : SAMap (X × Y) Prop // ∀ x, ∃! y, p (x,y)} =>
    fun f => ∀ x y, p.val (x,y) ↔ f x = y
  · rintro ⟨p,h⟩
    dsimp
    choose f hf hu using h
    have he (x y) : f x = y ↔ p (x,y) :=
      ⟨by rintro rfl; exact hf x, fun h => (hu x y h).symm⟩
    exact ⟨⟨f, SA.of_iff _ (by sadef) he⟩, fun x y => (he x y).symm⟩
  · intro f
    exact ⟨⟨⟨fun z => f z.1 = z.2, by sadef⟩,
      fun x => ⟨f x,rfl,fun _ h => h.symm⟩⟩, fun _ _ => Iff.rfl⟩
  · eff_apply can_enum_subtype
    · eff_apply enum_pred
      eff
    · eff_intro' p
      eff_apply can_semi_of_decide
      eff_apply decide
      esa_eff
  · eff_intro' p f h
    eff_rep
    eff_apply via_graph X Y f (fun x y => p.val (x,y)) h
    · eff
    · esa_eff

@[effect] theorem enum_point :
    Can (ESA X, enumerate (SAPoint X)) := by
  eff_intro' X
  eff_enum fun f : SAMap Unit X => ⟨f (), f.sa⟩
  · exact fun x => ⟨⟨fun _ => x.val, x.sa⟩, rfl⟩
  · eff
  · esa_eff

theorem search_map :
    Can (ESA X Y, ALL p : (X → Y) → Prop,
      ALL _ : ∃ f, SA ∅ f ∧ p f,
      (SAINPUT f : X → Y, semi (p f)) ⟶ₑ
      SOME f, ensureE (p f) (esa f)) := by
  eff_intro' X Y p h +alg
  eff_obtain f hf : FIND f : SAMap X Y, p f
  · eff_search
    · exact h.elim fun f hf => ⟨⟨f,hf.1⟩, hf.2⟩
    · eff
    · eff_intro' f
      eff_apply alg f
      esa_eff
  eff_use f
  eff_split
  · esa_eff
  · exact hf

section Points

variable [SA.QE]

theorem find_point :
    Can (ESA X, SAINPUT p : X → Prop,
      ALL _ : ∃ x, p x, FIND x : SAPoint X, p x) := by
  eff_intro' X p h
  eff_search
  · have : SAObject ∅ X := by esa_sa
    obtain ⟨x,hx,hx'⟩ := (show SA ∅ p by esa_sa).point h
    exact ⟨⟨x,hx'⟩,hx⟩
  · eff
  · eff_intro' x
    eff_apply can_semi_of_decide
    eff_apply decide
    esa_eff

theorem point :
    Can (ESA X, SAINPUT p : X → Prop,
      ALL _ : ∃ x, p x, SOME x, ensureE (p x) (esaC x)) := by
  eff_intro' X p h
  eff_obtain x hx := find_point X p h
  · eff
  · eff
  eff_use x
  eff_split
  · esa_eff
  · exact hx

end Points


/-- List all elements of a finite semialgebraic set. -/
theorem list_points :
    Can (ESA X, SAINPUT p : X → Prop,
      ALL _ : {x | p x}.Finite, FIND l : List (SAPoint X),
        ∀ x, p x ↔ ∃ y ∈ l, y.val = x) := by
  eff_intro' X p h
  eff_search
  · have : SAObject ∅ X := by esa_sa
    let _ := h.fintype
    let s := {x | p x}
    let inc (x : s) := SAPoint.mk x.val (SA.const_of_finite (by esa_sa) h x.property)
    refine ⟨Finset.univ.toList.map inc, fun x => ?_⟩
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨_,⟨⟨_,hx⟩,rfl⟩,rfl⟩, by rintro ⟨_,⟨z,rfl⟩,rfl⟩; exact z.property⟩
  · eff
  · eff_intro' l
    eff_apply can_semi_of_decide
    eff_apply decide
    esa_eff

theorem finite_points :
    Can (ESA X, ALL [Finite X], finData (SAPoint X)) := by
  eff_intro' X
  eff_split
  · esa_eff
  eff_obtain l hl := list_points X (fun _ => True) (Set.toFinite _)
  · eff
  · esa_eff
  eff_use l
  · eff
  · intro x
    obtain ⟨y,hy,h⟩ := (hl x).mp trivial
    exact (show y = x by ext; exact h) ▸ hy

end esa


namespace SAMap

variable {X : Type} [SACoord X]

/-- Use semialgebraic predicates as sets. -/
def asSet (p : SAMap X Prop) : Set X := {x | p x}

lemma mem_asSet (p : SAMap X Prop) (x : X) : x ∈ p.asSet ↔ p x := Iff.rfl

@[sadef comp] lemma sa_asSet (p : SAMap X Prop) :
    SA ∅ (fun x => x ∈ p.asSet) :=
  p.sa

@[effect] theorem esa_asSet [ESABase] :
    Can (ECODE D X, ALL [SACoord X],
      INPUT p : SAMap X Prop, SAINPUT f : D → X,
      esa (fun d => f d ∈ p.asSet)) := by
  simp only [mem_asSet]
  esa_eff

end SAMap

lemma can_esaC_real [ESATheory] {x : ℝ} :
    Can (esaC x) ↔ IsAlgebraic ℚ x :=
  (can_esaC_iff (by eff)).trans SA.const_real_empty_iff

lemma can_esaC_complex [ESATheory] {x : ℂ} :
    Can (esaC x) ↔ IsAlgebraic ℚ x :=
  (can_esaC_iff (by eff)).trans SA.const_complex_empty_iff

end OAI.NumberTheory.Transcendence.Effective
