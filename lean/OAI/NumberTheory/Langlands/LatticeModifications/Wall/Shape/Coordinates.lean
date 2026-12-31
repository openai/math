module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Matrices

/-! Raw coordinates: matrix blocks and digit indices. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

variable {R : Roster} (S : Shape R)

/-- Matrix blocks in raw data. -/
abbrev Block := S.Panel ⊕ R.I

namespace Block

variable {S}

abbrev count : S.Block → ℕ
  | .inl p => (S.profile p.1).size p.2
  | .inr _ => R.n

abbrev Factors : S.Block → Type
  | .inl p => (S.profile p.1).Factors p.2
  | .inr _ => R.E

instance : ∀ b : S.Block, Fintype b.Factors
  | .inl _ => inferInstanceAs (Fintype ((S.profile _).Factors _))
  | .inr _ => inferInstanceAs (Fintype R.E)

instance : ∀ b : S.Block, DecidableEq b.Factors
  | .inl _ => inferInstanceAs (DecidableEq ((S.profile _).Factors _))
  | .inr _ => inferInstanceAs (DecidableEq R.E)

abbrev Idx (b : S.Block) := b.Factors × Fin b.count × Fin b.count

abbrev GaugeBlock (b : S.Block) (A : Type) [CommRing A] := Gauge b.count b.Factors A

end Block


namespace Matrices

variable {S} {A B : Type} [CommRing A] [CommRing B]

def block (x : S.Matrices A) : ∀ b : S.Block, b.GaugeBlock A
  | .inl p => (x p.1).1 p.2
  | .inr i => (x i).2

def pack (x : ∀ b : S.Block, b.GaugeBlock A) : S.Matrices A :=
  fun i => (fun j => x (.inl ⟨i,j⟩), x (.inr i))

@[simp] lemma block_pack (x : ∀ b : S.Block, b.GaugeBlock A) :
    block (pack x) = x := by funext b; cases b <;> rfl

@[simp] lemma pack_block (x : S.Matrices A) : pack (block x) = x := rfl

def equiv : S.Matrices A ≃* ∀ b : S.Block, b.GaugeBlock A where
  toFun := block
  invFun := pack
  left_inv := pack_block
  right_inv := block_pack
  map_mul' _ _ := by funext b; cases b <;> rfl

lemma block_map (f : A →+* B) (x : S.Matrices A) (b : S.Block) :
    block (map f x) b = Gauge.map f (block x b) := by cases b <;> rfl

lemma map_pack (f : A →+* B) (x : ∀ b : S.Block, b.GaugeBlock A) :
    map f (pack x) = pack (fun b => Gauge.map f (x b)) := rfl

lemma ext_block {x y : S.Matrices A} (h : ∀ b, block x b = block y b) : x = y :=
  equiv.injective (funext h)

end Matrices

abbrev Entry := (b : S.Block) × b.Idx

abbrev Full (l : ℕ) := S.Entry × Fin l


def Entry.Divided {S} : Entry (S : Shape R) → Prop
  | ⟨.inl p, e,i,j⟩ =>
    let s := (S.profile p.1).step p.2
    s.High e i ∧ ¬ s.High e j
  | ⟨.inr _, _⟩ => False

open Classical in
instance {S : Shape R} (i : S.Entry) : Decidable i.Divided := inferInstance

abbrev Rung := {i : S.Entry // i.Divided}
abbrev Wing (l : ℕ) := {d : S.Full l // ¬ (d.1.Divided ∧ d.2.val = 0)}

variable {S}

def toRung : ((i : R.I) × (S.profile i).SliceIdx) → S.Rung
  | ⟨i,p,b,c⟩ => ⟨⟨.inl ⟨i,p⟩,_,b.1,c.1⟩,⟨b.2,c.2⟩⟩

lemma bijective_toRung : Function.Bijective (toRung (S := S)) := by
  constructor
  · rintro ⟨i,p,⟨b,_⟩,⟨c,_⟩⟩ ⟨k,q,⟨d,_⟩,⟨e,_⟩⟩ h
    unfold toRung at h
    cases h
    rfl
  rintro ⟨⟨(⟨i,p⟩|k),e,b,c⟩,h⟩
  · have he := ((S.profile i).step p).factor_of_mixed h.1 h.2
    subst e
    exact ⟨⟨i,p,⟨b,h.1⟩,⟨c,h.2⟩⟩,rfl⟩
  · exact False.elim h

lemma card_rung : Fintype.card S.Rung = S.dim := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ bijective_toRung), Fintype.card_sigma]
  simp only [dim, Profile.card_sliceIdx]


variable {l : ℕ} [NeZero l]

def fullEquiv : S.Rung ⊕ S.Wing l ≃ S.Full l where
  toFun := Sum.elim (fun i => (i.1,0)) Subtype.val
  invFun := fun d => if h : d.1.Divided ∧ d.2.val = 0
    then .inl ⟨d.1,h.1⟩ else .inr ⟨d,h⟩
  left_inv := by
    rintro (i|d)
    · simp [i.2]
    · simpa using d.2
  right_inv := by
    intro d
    by_cases h : d.1.Divided ∧ d.2.val = 0
    · dsimp; rw [dite_eq_left h]; exact Prod.ext rfl (Fin.ext h.2.symm)
    · dsimp; rw [dite_eq_right h]; rfl

lemma card_full : Fintype.card (S.Full l) = S.dim + Fintype.card (S.Wing l) := by
  rw [← Fintype.card_congr fullEquiv, Fintype.card_sum, card_rung]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
