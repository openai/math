module
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-! More general lenses for the point job (appointment on actual words). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Terrain

open Supply Filter Finset

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

def landX (T : I → Terrain l y) (t : Terrain l y)
    (x : Badge → Chip) (k : I → MicroLens) : Station I l y where
  x := x
  lens := k
  s i := (T i).sched
  s0 := t.sched
  v i := (T i).venue
  v0 := t.venue

variable {U : UFrame I} {T : I → Terrain l y} {t : Terrain l y}
  {x : Badge → Chip} {k : I → MicroLens} {f : Face} {A : Badges}

theorem Climate.validX (h : Climate U f T t)
    (face : A.face ⊆ f) (flight : Flight U A x (fun i => (k i).micro)) :
    (landX T t x k).Valid U A := by
  have col {b} (hb : b ∈ A) := face (mem_image_of_mem _ hb)
  have slots : A.slots ⊆ f.slots := by
    intro _ hi
    obtain ⟨_, hb, rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem Prod.fst (col hb)
  exact {
    legal _ i := h.legal _ (slots i)
    standard _ i := h.standard _ (slots i)
    v _ i := h.venue _ (slots i)
    strict _ hb := h.chamber _ (col hb)
    s := {
      side := fun _ hb => h.side _ (col hb)
      color := fun _ hb => h.colors _ (col hb)
      reference := fun _ _ => tendsto_const_nhds
      score := fun _ _ => tendsto_const_nhds
    }
    flight := flight
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Terrain
