module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Phonograph
public import OAI.NumberTheory.Langlands.LatticeModifications.Fanfare
import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Deal
import OAI.NumberTheory.Langlands.LatticeModifications.Jubilee
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Hush

/-! Installing a deck. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Crochet
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} (s : Study l I)

lemma premiere {c : Census} (parade : c.Parade l) :
    ∃ t : Deck s, c.accept t.k ∧ t.Ready := by
  obtain ⟨D,k,acc,fit,_⟩ :=
    Census.issue_rise parade.toBasic (z s) (fun _ => standard s) (fun _ => .inl s.ordinary)
  obtain ⟨a,m⟩ := parade.piano (g s)
  obtain ⟨p,music⟩ := m acc
  obtain ⟨n,hn,h⟩ := hush s.root
  obtain ⟨d,hd,dvd,b,f,deal,size,b₂⟩ := exists_deal_multiple l n 1 hn
  obtain ⟨X,onX⟩ := k.nonempty
  obtain ⟨Y,_,_,u,voice⟩ := parade.motet acc onX deal {false}
  exact ⟨⟨D,k,b,d,p⟩,acc,fit,size,h d hd dvd b b₂,⟨a,music⟩,Y,u,voice⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
