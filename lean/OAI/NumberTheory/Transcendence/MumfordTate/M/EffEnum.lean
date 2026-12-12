module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoRun
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellDefs
public import OAI.NumberTheory.Transcendence.Eff.MoreTools

/-!
# Index types and enumeration tools
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Groups

/-- Searchable finite index types: like `EFI` but with the representation
restricted as in `SIndex`. -/
structure SEFI extends EFI where
  simple : SimpleIndex α

instance : CoeSort SEFI Type := ⟨fun i => i.α⟩

instance : ERep SEFI := .via SEFI.toEFI

@[effect] lemma SEFI.toData :
    Can (INPUT i : SEFI, getE i.toEFI) := by
  eff_intro (i,h)
  eff_apply h

/-- Giving any finite index type a searchable representation. -/
def SEFI.on (i : FI) : SEFI where
  toFI := i
  rep := (SimpleIndex.exists_rep i).choose
  simple := (SimpleIndex.exists_rep i).choose_spec

def SEFI.fromIndex (i : SIndex) : SEFI := by
  classical
  exact { α := i, simple := i.simple }

@[effect] lemma SEFI.enum [CellEnum] : Can (enumerate SEFI) := by
  eff_enum SEFI.fromIndex
  · rintro ⟨@⟨@⟨i,d,f⟩,r⟩,h⟩
    have : d = Classical.typeDecidableEq i := Subsingleton.elim ..
    subst d
    exact ⟨{ ty := i, simple := h }, rfl⟩
  · eff_apply CellEnum.index
  · eff_intro (i,h)
    eff_apply h

/-! ## Enumerating subsets -/

universe u v

theorem can_enum_range :
    Can (ALL (A : Type u) [ERep A] (B : Type v) [ERep B],
      enumerate A ⟶ₑ INPUT f : A → B, enumerate (Set.range f)) := by
  eff_intro A _ B _ _ f
  eff_enum Set.rangeFactorization f
  · exact Set.rangeFactorization_surjective
  · eff
  · eff_intro x
    eff_change getE (f x)
    eff

theorem can_enum_union :
    Can (ALL (A : Type u) [ERep A] (s t : Set A),
      enumerate s ⟶ₑ enumerate t ⟶ₑ enumerate ↥(s ∪ t)) := by
  eff_intro A _ s t _ _
  eff_enum (Sum.elim (fun x : s => (⟨x, .inl x.property⟩ : ↥(s ∪ t)))
    (fun x : t => ⟨x, .inr x.property⟩))
  · rintro ⟨x,h|h⟩
    · exact ⟨.inl ⟨x,h⟩,rfl⟩
    · exact ⟨.inr ⟨x,h⟩,rfl⟩
  · eff
  · eff

theorem can_enum_iUnion :
    Can (ALL (A : Type u) [ERep A] (B : Type v) [ERep B] (s : A → Set B),
      enumerate A ⟶ₑ (INPUT x, enumerate (s x)) ⟶ₑ enumerate (⋃ x, s x)) := by
  eff_intro A _ B _ s _ _
  eff_enum fun p : Σ x, s x =>
    (⟨p.2, Set.mem_iUnion.mpr ⟨p.1,p.2.property⟩⟩ : ↥(⋃ x, s x))
  · rintro ⟨y,h⟩
    obtain ⟨x,h⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨x,y,h⟩,rfl⟩
  · eff
  · eff

end OAI.NumberTheory.Transcendence.Effective
