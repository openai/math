module

public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Groups.Group.Rational
import OAI.NumberTheory.Transcendence.Groups.Affine.Topology
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Group

/-!
# Class tests: traces with insertion

A class test below is the trace in an algebraic representation, with
an insertion of a commuting endomorphism. It takes the same value on
an element and its semisimple part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Two elements have semisimple parts conjugate under G. -/
def SSConj (G : Subgroup (GL n ℂ)) (x y : GL n ℂ) : Prop :=
  ∃ g ∈ G, g * ssPart x * g⁻¹ = ssPart y

variable {G : Subgroup (GL n ℂ)}

lemma SSConj.refl (G : Subgroup (GL n ℂ)) (x : GL n ℂ) : SSConj G x x :=
  ⟨1, G.one_mem, by simp⟩

lemma SSConj.symm {x y} (h : SSConj G x y) : SSConj G y x := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, G.inv_mem hg, by rw [← he]; group⟩

lemma SSConj.trans {x y z} (h : SSConj G x y) (h' : SSConj G y z) : SSConj G x z := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨k, hk, hk'⟩ := h'
  exact ⟨_, G.mul_mem hk hg, by rw [← hk', ← he]; group⟩

namespace Separation

theorem trace_mul_of_ssPart (g : GL n ℂ) (C : Matrix n n ℂ)
    (hg : Commute g.val C) (hs : Commute (ssPart g).val C) :
    ((ssPart g).val * C).trace = (g.val * C).trace := by
  symm
  rw [← sub_eq_zero, ← trace_sub, ← sub_mul]
  exact (isNilpotent_trace_of_isNilpotent
    ((hg.sub_left hs).isNilpotent_mul_right (isNilpotent_sub_ssPart g))).eq_zero

theorem trace_mul_conj (g : GL n ℂ) (A C : Matrix n n ℂ) (h : Commute g.val C) :
    (g.val * A * (g⁻¹).val * C).trace = (A * C).trace := by
  rw [trace_mul_comm _ C, ← mul_assoc, ← mul_assoc, ← h.eq, mul_assoc g.val,
    trace_mul_comm _ (g⁻¹).val, ← mul_assoc, Units.inv_mul, one_mul, trace_mul_comm]

theorem ssPart_conj [StructureTheory] (g x : GL n ℂ) :
    ssPart (g * x * g⁻¹) = g * ssPart x * g⁻¹ := by
  let G : Subgroup (GL n ℂ) := ⊤
  have hz : ZClosed (G : Set (GL n ℂ)) := zClosed_univ
  let f : G →* GL n ℂ := (MulAut.conj g).toMonoidHom.comp G.subtype
  exact (hz.theory.map_ssPart f (regular_const.mulAut_conj regular_subtype_val)
    ⟨x, trivial⟩).symm

end Separation

lemma SSConj.conj [StructureTheory] (x) {g} (hg : g ∈ G) :
    SSConj G x (g * x * g⁻¹) :=
  ⟨_, hg, (Separation.ssPart_conj g x).symm⟩

private lemma ssLift [StructureTheory] (hz : ZClosed (G : Set (GL n ℂ)))
    {f : G →* GL m ℂ} (hf : Regular f)
    (hu : ∀ g : G, f g = 1 → IsUnip g.val)
    {x y : G} (hc : ssPart (f x) = ssPart (f y)) :
    SSConj G x.val y.val := by
  rw [← hz.theory.map_ssPart f hf, ← hz.theory.map_ssPart f hf] at hc
  obtain ⟨u, _, he⟩ := hz.theory.conj_of_equal_image f hf hu
    (by exact isSS_ssPart x.val) (by exact isSS_ssPart y.val) hc
  exact ⟨u.val, u.property, congrArg Subtype.val he⟩

/-- Reflection through homomorphisms with unipotent kernel. -/
lemma SSConj.of_range [StructureTheory] (hz : ZClosed (G : Set (GL n ℂ)))
    {f : G →* GL m ℂ} (hf : Regular f)
    (hu : ∀ g : G, f g = 1 → IsUnip g.val)
    {x y : G} (hc : SSConj f.range (f x) (f y)) :
    SSConj G x.val y.val := by
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hc
  have hc : SSConj G (k * x * k⁻¹).val y.val := by
    apply ssLift hz hf hu
    rwa [map_mul, map_mul, map_inv, Separation.ssPart_conj]
  exact (SSConj.conj _ k.property).trans hc

variable {K : Type} [Field K] [Algebra K ℂ]

/-- Trace with insertion in an algebraic representation, defined over K. -/
structure ClassTest (K : Type) [Field K] [Algebra K ℂ] (G : Subgroup (GL n ℂ)) where
  idx : FI
  ρ : G →* GL idx ℂ
  C : Matrix idx idx ℂ
  bimodule (g : G) : Commute (ρ g).val C
  regular : Regular ρ
  rational : RationalOn K ρ
  coeff : IsRationalPoint K C

namespace ClassTest

variable (t : ClassTest K G)

/-- Value of a class test. -/
def value (g : G) : ℂ :=
  ((t.ρ g).val * t.C).trace

theorem regular_value : Regular t.value :=
  (t.regular.units_val.mul regular_const).matrix_trace

theorem value_conj (x g : G) :
    t.value (g * x * g⁻¹) = t.value x := by
  unfold value
  rw [map_mul, map_mul, map_inv]
  exact Separation.trace_mul_conj _ _ _ (t.bimodule g)

theorem value_ssPart [StructureTheory] (hz : ZClosed (G : Set (GL n ℂ))) (g : G) :
    t.value ⟨_, hz.theory.ssPart_mem g.property⟩ = t.value g := by
  unfold value
  rw [hz.theory.map_ssPart _ t.regular]
  apply Separation.trace_mul_of_ssPart _ _ (t.bimodule g)
  rw [← hz.theory.map_ssPart _ t.regular]
  exact t.bimodule _

theorem value_eq_of_ssConj [StructureTheory] (hz : ZClosed (G : Set (GL n ℂ)))
    {x y : G} (h : SSConj G x.val y.val) :
    t.value x = t.value y := by
  obtain ⟨k, hk, he⟩ := h
  rw [← t.value_ssPart hz x, ← t.value_ssPart hz y, ← t.value_conj _ ⟨k, hk⟩]
  exact congrArg t.value (Subtype.ext he)

omit [DecidableEq n] in
lemma twist_trace (σ : GalC) (A : Matrix n n ℂ) :
    twist σ A.trace = (twist σ A).trace :=
  map_sum σ _ _

theorem rational_value : RationalOn K t.value := by
  intro σ hσ x hx hx'
  rw [value, twist_trace, twist_matrix_mul, t.coeff _ hσ]
  rw [value, ← t.rational σ hσ x hx hx']
  rfl

/-- Test with identity insertion: ordinary trace. -/
def ofCharacter (ρ : G →* GL m ℂ) (h : Regular ρ) (hK : RationalOn K ρ) :
    ClassTest K G where
  idx := .of m
  ρ := ρ
  C := 1
  bimodule _ := Commute.one_right _
  regular := h
  rational := hK
  coeff := isRationalPoint_one

/-- Pull a test back along a homomorphism. -/
def pull {H : Subgroup (GL m ℂ)} (f : H →* G) (hf : Regular f)
    (hK : RationalOn K (fun x => (f x).val)) :
    ClassTest K H where
  idx := t.idx
  ρ := t.ρ.comp f
  C := t.C
  bimodule g := t.bimodule (f g)
  regular := t.regular.comp hf
  rational := t.rational.comp hK
  coeff := t.coeff

end ClassTest

/-- For a family of regular functions, finitely many already separate the
same pairs of points. Use Noetherianity on pairs. -/
theorem exists_finite_regular_tests {X Y : Type} [Preaffine X] [Preaffine Y]
    [ZFiniteType X] [ZSeparated Y]
    {ι : Type*} {f : ι → X → Y} (hf : ∀ i, Regular (f i)) :
    ∃ (n : ℕ) (g : Fin n → ι), ∀ x y,
      (∀ j, f (g j) x = f (g j) y) ↔ ∀ i, f i x = f i y := by
  let s (i : ι) : Set (X × X) := {p | f i p.1 = f i p.2}
  obtain ⟨t, ht⟩ := exists_finite_iInter_zClosed (f := s) fun i =>
    ((hf i).comp regular_fst).zClosed_eq ((hf i).comp regular_snd)
  let e := Fintype.equivFin (↥t)
  refine ⟨_, fun j => (e.symm j).val, fun x y => ⟨fun h i => ?_, fun h _ => h _⟩⟩
  suffices hp : (x, y) ∈ ⋂ i, s i from mem_iInter.mp hp i
  rw [← ht]
  refine mem_iInter₂.mpr fun j hj => ?_
  change f j x = f j y
  simpa only [e.symm_apply_apply] using h (e ⟨j, hj⟩)

end OAI.NumberTheory.Transcendence.Groups
