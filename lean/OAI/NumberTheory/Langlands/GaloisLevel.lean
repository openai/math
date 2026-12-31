module

public import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
public import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Levels of the absolute Galois group of a number field

Index by extensions with chosen closure map.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

/-- An extension of number fields with chosen closure map. -/
structure NFLevel (F : Type) [Field F] where
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  emb : ClosureHom F K

attribute [instance] NFLevel.field NFLevel.numberField

variable {F K : Type} [Field F] [Field K]

abbrev ClosureHom.level [NumberField K] (i : ClosureHom F K) : NFLevel F := ⟨K, i⟩

namespace NFLevel

variable [NumberField F]

instance : Inhabited (NFLevel F) := ⟨(ClosureHom.id F).level⟩

lemma exists_level (S : Subgroup (AbsGal F)) (hS : IsOpen (S : Set (AbsGal F))) :
    ∃ l : NFLevel F, l.emb.range = S := by
  obtain ⟨L, _, f, hf, hr⟩ := ClosureHom.exists_range ⟨S, hS⟩
  let := f.base.toAlgebra
  have : FiniteDimensional F L := hf
  have : NumberField L := NumberField.of_module_finite F L
  exact ⟨f.level, hr⟩

open Topology Filter

lemma exists_normal_level {S : Set (AbsGal F)} (hS : S ∈ 𝓝 1) :
    ∃ l : NFLevel F, l.emb.range.Normal ∧ (l.emb.range : Set (AbsGal F)) ⊆ S := by
  obtain ⟨E, _, _, h⟩ := (krullTopology_mem_nhds_one_iff_of_normal ..).mp hS
  obtain ⟨l, hl⟩ := exists_level _ E.fixingSubgroup_isOpen
  use l
  rw [hl]
  exact ⟨(InfiniteGalois.normal_iff_isGalois _).mpr ⟨⟩, h⟩

lemma eventually_range (l : NFLevel F) : ∀ᶠ g in 𝓝 1, g ∈ l.emb.range :=
  (l.emb.isOpen_range l.emb.finite).mem_nhds l.emb.range.one_mem

lemma exists_sublevel (l : NFLevel F) {P : AbsGal F → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ m : NFLevel F, m.emb.range ≤ l.emb.range ∧ ∀ g ∈ m.emb.range, P g := by
  obtain ⟨m, _, hm⟩ := exists_normal_level (l.eventually_range.and h)
  exact ⟨m, fun _ hg => (hm hg).1, fun _ hg => (hm hg).2⟩

lemma directed (l m : NFLevel F) :
    ∃ n : NFLevel F, n.emb.range ≤ l.emb.range ∧ n.emb.range ≤ m.emb.range := by
  obtain ⟨n, h, h'⟩ := l.exists_sublevel m.eventually_range
  exact ⟨n, h, fun _ => h' _⟩

end NFLevel
end OAI.NumberTheory.Langlands
