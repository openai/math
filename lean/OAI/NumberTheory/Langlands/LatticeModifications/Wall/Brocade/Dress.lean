module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Ceremony
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula

/-!
# An invoice representing an ordinary wage

The two key properties are syntactic award eligibility with star,
and the expansion on actual labels. No summit geometry here.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade

open Peak

variable {R : Roster} {S : Shape R}
variable {σ : Type} [Finite σ]
variable (m : Brocade S)
variable {A : Ordnance S}
variable (d : Dial S σ)
variable (c : m.Seal A.D)
variable (n : ℕ+)
variable (a : Regalia S.Panel)
variable (u : S.Panel → σ → ℝ)

structure Dresses (φ : A.D.D → ℂ) (X : A.Rig)
    (p : Invoice ((A.alcove d).q X).dir) : Prop where
  lifts : d.Lifts u
  backing : ∃ U : p.I → Set A.D.Stone,
    (∀ x, φ x = ∑ i ∈ p.s, (U i).indicator (fun _ => p.weight i) (A.D.plaques.diagram x)) ∧
    ∀ i ∈ p.s, ∃ v w, let g : A.Award d := ⟨X,v,w,p.script i⟩
      g.Valid n ∧ g.Star a u ∧ m.Prices c n (U i) g.X g.fee

lemma dresses_empty (lift : d.Lifts u) (X : A.Rig) :
    m.Dresses d c n a u 0 X (.empty _) :=
  ⟨lift,fun _ => ∅,fun _ => Finset.sum_empty.symm,
    fun _ h => (Finset.notMem_empty _ h).elim⟩

variable {m d c n a u}

lemma Dresses.eligible {φ X p} (h : m.Dresses d c n a u φ X p) : p.Eligible := by
  obtain ⟨_,_,s⟩ := h.backing
  intro i hi
  obtain ⟨_,_,v,_⟩ := s i hi
  exact v.eligible

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade
