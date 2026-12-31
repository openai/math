module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Input
public import OAI.NumberTheory.Langlands.LatticeModifications.Shelf

/-!
# Main split coordinates as shelf
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
  {R : Type} [CommRing R]

/-- False indexes the standard block, true the dual block. -/
def lane : Bool ↪ Part where
  toFun b := if b then .dual else .std
  inj' := by decide

def shelf : Shelf S.Main S.n S.Emb Bool where
  col := ⟨fun x ↦ (lane x.1, x.2.2, S.idxEmb.symm x.2.1), by
    intro ⟨_,_,_⟩ ⟨_,_,_⟩
    simp; aesop⟩

lemma shelf_strip (b e i) :
    S.shelf.strip b e i = (lane b, i, S.idxEmb.symm e) := rfl

lemma shelf_range (i : S.Main) :
    i ∈ Set.range S.shelf.col ↔ ¬ (i.1 = .triv ∨ i.1 = .extra) := by
  obtain ⟨a,i,e⟩ := i
  obtain ⟨e,rfl⟩ := S.idxEmb.symm.surjective e
  constructor
  · rintro ⟨⟨b,_,_⟩,h⟩
    rw [← h]
    change ¬ (lane b = .triv ∨ lane b = .extra)
    cases b <;> decide
  · cases a
    · exact fun _ ↦ ⟨(false,_,_), rfl⟩
    · exact fun _ ↦ ⟨(true,_,_), rfl⟩
    · simp
    · simp

def loadRows : (S.Rows R × S.Rows R) →* (Bool → Gauge S.n S.Emb R) :=
  MonoidHom.pi (fun b ↦ S.select (lane b))

lemma loadRows_false (x : S.Rows R × S.Rows R) :
    S.loadRows x false = x.1 := rfl

lemma loadRows_true (x : S.Rows R × S.Rows R) :
    S.loadRows x true = (fun e ↦ MGL.contragredient (x.2 e)) := rfl

lemma splitW_fill (x : S.Rows R × S.Rows R) :
    S.splitW x = S.shelf.fill (S.loadRows x) := by
  ext i j
  rw [splitW_apply]
  induction i,j using S.shelf.entry_induction
  case diag =>
    rw [Shelf.fill_diag, shelf_strip, shelf_strip]
    simp; rfl
  case other j hj =>
    rw [Shelf.fill_other _ _ hj, ite_eq_right]
    rw [shelf_strip]
    rintro ⟨h,h'⟩
    refine hj ⟨j.2.1, ?_⟩
    rw [shelf_strip]
    exact Prod.ext (by exact h) (Prod.ext rfl h')
  case row i j hi =>
    rw [Shelf.fill_row _ _ hi]
    rw [S.shelf_range, not_not] at hi
    rcases hi with hi | hi
    all_goals
      rw [hi]
      simp [select, Matrix.one_apply, Prod.ext_iff, hi, ← ite_and]
      split <;> split <;> simp_all

variable {S} in
lemma Scope.combine_fill {p} (l : S.Scope p) (x) :
    l.combine x = l.Bf⁻¹ * S.shelf.fill (S.loadRows x) * l.Bf := by
  rw [← splitW_fill, combine]
  exact congrArg _ (inv_inv _)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
