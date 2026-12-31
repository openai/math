module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SheetCol

/-!
# Sheets in arbitrary shapes

Include the empty word (formal sheet, not a valid sheet), for the
coherence calculation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {X : C}

def emptySheet (S : Stage M N C) : Sheet S (tUnit C) where
  w := .one
  E := tUnit N
  ι := Empty
  r := ⟨Empty.elim,Empty.elim,fun i => Empty.elim i⟩
  inc := (tLUnit _).inv ≫ₐ _ ◁ₐ S.amp.unit.hom

/-- Bigger word with its slot enumeration. -/
structure Home (s : Sheet S X) (u : Shape) where
  room : Sheet S (u.pow X)
  key : room.slot ≃ u.pos × s.slot

namespace Home

variable (s : Sheet S X)

@[instance_reducible]
def nil : Home s .one :=
  ⟨emptySheet S, Equiv.equivOfIsEmpty Empty (Empty × _)⟩

@[instance_reducible]
def leaf : Home s .leaf :=
  ⟨s,(Equiv.punitProd s.slot).symm⟩

variable {s} {u v : Shape}

def keyPair {x y i j k : Type} (f : x ≃ i × k) (g : y ≃ j × k) :
    x ⊕ y ≃ (i ⊕ j) × k :=
  (Equiv.sumCongr f g).trans (Equiv.sumProdDistrib _ _ _).symm

@[instance_reducible]
def pair (a : Home s u) (b : Home s v) : Home s (.pair u v) :=
  ⟨a.room.tensor b.room, keyPair a.key b.key⟩

variable (s)

@[instance_reducible]
def standard : (u : Shape) → Home s u :=
  Shape.rec (motive := Home s) (nil s) (leaf s) (fun _ _ => pair)

end Home

/-- The keys of the word sheet, enumerated recursively. -/
@[instance_reducible]
def keys (s : Sheet S X) : (w : Tree) → (s.word w).slot ≃ w.pos × s.slot :=
  Tree.rec (motive := fun w => (s.word w).slot ≃ w.pos × s.slot)
    (Equiv.punitProd s.slot).symm
    (fun _ _ k l => Home.keyPair k l)

lemma keys_left (s : Sheet S X) (w v : Tree) (i : (s.word w).slot) :
    keys s (w.pair v) (Sum.inl i) =
      (Sum.inl (keys s w i).1, (keys s w i).2) := rfl

lemma keys_right (s : Sheet S X) (w v : Tree) (j : (s.word v).slot) :
    keys s (w.pair v) (Sum.inr j) =
      (Sum.inr (keys s v j).1, (keys s v j).2) := rfl

lemma home_word (s : Sheet S X) (w : Tree) :
    Home.standard s w.shape = ⟨s.word w,keys s w⟩ := by
  induction w with
  | leaf => rfl
  | pair w v ih jh => exact congrArg₂ Home.pair ih jh

/-- Move both passive and slots on a room. -/
def pairMove {w v : Ctx Noise} {E F : N} (S : Stage M N C)
    (e : Ctx.Iso w v) (f : IsoA E F) :
    IsoA (S.room w E) (S.room v F) :=
  (e.coh S.slot).tensor (S.amp.toAF.iso f)

/-- Square intertwining the sheet entrances upon
slot reindex and some passive isomorphism. -/
def Renovate {Y : C} (s : Sheet S X) (t : Sheet S Y)
    (x : IsoA X Y) (e : s.w.Iso t.w) : Prop :=
  ∃ f, s.inc ≫ₐ (pairMove S e f).hom = x.hom ≫ₐ t.inc

namespace Home

variable {s : Sheet S X} {u v : Shape}

def Shift (a : Home s u) (b : Home s v)
    (x : IsoA (u.pow X) (v.pow X)) (p : u.pos ≃ v.pos) : Prop :=
  ∃ e, Renovate a.room b.room x e ∧
    ∀ i, b.key (e.equiv i) = (p (a.key i).1, (a.key i).2)

end Home
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
