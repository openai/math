module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Glint
public import OAI.NumberTheory.Langlands.BiproConcrete

/-! Stacking tracks and diamonds. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Rees
variable {V : Type} {E : V → V → Type} {C D : Ac.{0}}

variable {I : Type} [Finite I]

lemma diamond_bp [Abel C] {O X Y Z : I → C} {a : ∀ i, Mor (O i) (X i)}
    {b : ∀ i, Mor (O i) (Y i)} {c : ∀ i, Mor (X i) (Z i)} {d : ∀ i, Mor (Y i) (Z i)}
    (h : ∀ i, Diamond (a i) (b i) (c i) (d i)) :
    Diamond (bipro.map a) (bipro.map b) (bipro.map c) (bipro.map d) := by
  simp only [Diamond.elements] at *
  constructor
  · intro t ha hb
    refine bipro.el_ext (fun i => ?_)
    rw [Mor.map_zero]
    exact (h i).joint _ (by simpa using congrArg (bipro.proj _ i).act ha)
      (by simpa using congrArg (bipro.proj _ i).act hb)
  · intro x y
    constructor
    · intro e
      have k i : c i ((bipro.proj _ i).act x) = d i ((bipro.proj _ i).act y) := by
        simpa using congrArg (bipro.proj _ i).act e
      choose t u v using fun i => ((h i).kernel _ _).mp (k i)
      exact ⟨bipro.tuple t, bipro.el_ext (by simp [u]), bipro.el_ext (by simp [v])⟩
    · rintro ⟨t,rfl,rfl⟩
      refine bipro.el_ext fun i => ?_
      simpa using (((h i).kernel _ _).mpr ⟨(bipro.proj _ i).act t,rfl,rfl⟩)
  · intro z
    choose x y k using fun i => (h i).cover ((bipro.proj _ i).act z)
    exact ⟨bipro.tuple x,bipro.tuple y,bipro.el_ext (by simp [k])⟩

def team (X : I → Track E C) : Track E C where
  obj v := bipro fun i => (X i).obj v
  map e := bipro.map fun i => (X i).map e

variable {O X Y Z : I → Track E C}

def teamHom (u : ∀ i, (X i).Hom (Y i)) : (team X).Hom (team Y) where
  app v := bipro.map fun i => (u i).app v
  natural e := by
    simp [team, bipro.map_seq_map, Track.Hom.natural]

def teamIso (u : ∀ i, (X i).Iso (Y i)) : (team X).Iso (team Y) :=
  ⟨fun v => bipro.iso fun i => (u i).app v, (teamHom fun i => (u i).hom).natural⟩

def teamDesc {Y : Track E C} (u : ∀ i, (X i).Hom Y) : (team X).Hom Y where
  app v := bipro.desc fun i => (u i).app v
  natural e := by simp [team,bipro.map_desc,bipro.desc_seq,Track.Hom.natural]

variable [Abel C]

lemma glint_team (h : ∀ i, Glint (X i) (O i) (Y i) (Z i)) :
    Glint (team X) (team O) (team Y) (team Z) := by
  choose a b c d k using h
  exact ⟨teamHom a, teamHom b, teamHom c, teamHom d,
    fun v => diamond_bp fun i => k i v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
