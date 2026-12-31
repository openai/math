module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Greeting
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air

/-! Reading horizontal switches in the air gap. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped Topology Ac

variable {I : Type} {M : Machine I} [Serre.Available.{0}]

variable (r : PIT.Station I) (p : Lamps M) (x : Qty)

/-- Connection matching all receipts. -/
def Passage (a b : Batch M.N) : Prop :=
  (∃ r' : Receipts M a, Receipts.Valid r.U r') ∧
    (∃ r' : Receipts M b, Receipts.Valid r.U r') ∧
    ∃ f : Mor (house r p a) (house r p b), f.IsIso ∧
      ∀ P, Squeeze r x x P P → ∀ R R', Receipts.Valid r.U R → Receipts.Valid r.U R' →
        f.push (entry r R P) = entry r R' P

namespace Passage

variable {r p x} {a b c : Batch M.N}

lemma step (f : Tape M a b) (ha : ∃ R : Receipts M a, Receipts.Valid r.U R)
    (hb : ∃ R : Receipts M b, Receipts.Valid r.U R) (n : f.Neutral r p)
    (u : ∀ P : Plate p, Squeeze r x x P P → f.Sends r P P)
    (v : ∀ P : Plate p, Squeeze r x x P P → f.Fills r P P) :
    Passage r p x a b :=
  ⟨ha,hb,_, (f.neutral_iff_air ..).mp n,fun P q R R' h h' => le_antisymm
    ((f.sends_iff_air ..).mp (u P q) R R' h h')
    ((f.fills_iff_air ..).mp (v P q) R R' h h')⟩

lemma trans (u : Passage r p x a b) (v : Passage r p x b c) :
    Passage r p x a c := by
  obtain ⟨h,⟨R,e⟩,f,j,vf⟩ := u
  obtain ⟨_,k,g,l,vg⟩ := v
  refine ⟨h,k,_,j.seq l,fun P q A B s t => ?_⟩
  rw [Mor.seq_push, vf P q A R s e, vg P q R B e t]

lemma symm (u : Passage r p x a b) : Passage r p x b a := by
  obtain ⟨h,k,f,⟨g,r,l⟩,v⟩ := u
  refine ⟨k,h,g,⟨f,l,r⟩,fun P q A B s t => ?_⟩
  rw [← v P q B A t s,← Mor.seq_push,r,Mor.aid_push]

variable {z z' : Client M} {m m' : I → Marker} {d d' : ℝ}

lemma match_up (u : Passage r p x z.box b) (v : Speaking r x z m d) :
    ∃ f : Mor (voice r p z) (house r p b), Matches r x f := by
  obtain ⟨f,A,i,h,E⟩ := v.echo p
  obtain ⟨_,_,g,j,H⟩ := u
  refine ⟨_,i.seq j,fun P q B t => ?_⟩
  rw [Mor.seq_push,E,H P q A B h t]

lemma words (u : Passage r p x z.box z'.box)
    (v : Speaking r x z m d) (v' : Speaking r x z' m' d') :
    ∃ f : Mor (voice r p z) (voice r p z'), f.IsIso ∧
      ∀ P, Squeeze r x x P P → f.push (heard r z P) = heard r z' P := by
  obtain ⟨f,i,h⟩ := u.match_up v
  obtain ⟨g,A,⟨j,e,d⟩,k,G⟩ := v'.echo p
  refine ⟨f ≫ₐ j,i.seq ⟨g,d,e⟩,fun P q => ?_⟩
  rw [Mor.seq_push,h P q A k,← G,← Mor.seq_push,e,Mor.aid_push]

end Passage
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
