module

public import OAI.NumberTheory.Langlands.FPi
public import OAI.NumberTheory.Langlands.EN.Piece
public import OAI.NumberTheory.Langlands.PagesBasic

/-! Pieces and readings for finite labels. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab

variable {ι : Type} {A B C : Lab finiteKit}

namespace EN.Piece

def reading (p : Piece A B) : Reading A where
  part := Partn.ofFun p
  balanced := Partn.balanced_of_equiv p.coord.toEquiv (fun _ _ => Iff.rfl)

@[simp] lemma same_reading (p : Piece A B) (a b) :
    p.reading.part.same a b ↔ p a = p b := Iff.rfl

lemma reading_pull (p : Piece A B) (e : Gate C A) :
    (p.pull e).reading = p.reading.comap e.toEquiv := rfl

end EN.Piece

namespace Page

variable (p : Page A ι)

abbrev lab (i : ι) : Lab finiteKit := Lab.ofFinite (p.Letter i)

def parts : Parts A p.lab where
  get i a := p.enc a i
  isMap _ := True.intro
  bij := p.enc.bijective

variable [Finite ι]

abbrev subLab (s : Set ι) : Lab finiteKit :=
  Lab.fpi (fun i : s => p.lab i)

def piece (s : Set ι) : EN.Piece A (p.subLab s) :=
  ⟨p.subLab sᶜ, ⟨p.split s, True.intro⟩⟩

@[simp] lemma reading_piece (s : Set ι) :
    (p.piece s).reading = p.read s := rfl

end Page

lemma Reading.exists_piece (r : Reading A) :
    ∃ B, ∃ p : EN.Piece A B, p.reading = r := by
  obtain ⟨ι, _, p, s, rfl⟩ := r.exists_page
  exact ⟨_, p.piece s, rfl⟩

end OAI.NumberTheory.Langlands
