module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieLoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelOrchard

/-!
# Root orchards

The dimension ranking can be chosen so that all required terminal roots lie
over a single finite orchard.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

variable {R : Roster} {S : Shape R} {O : Layer S}
variable {X : Farm O}

/-- Assign any finitely many terminal roots to one orchard. -/
def Farm.Ladder.Ends (r : X.Ladder) : Prop :=
  ∀ (P : Set X.special.space.Pt), P.Finite →
    ∃ (N : ℕ) (b : Fin N → Badge S (baseAlg R.k)), Orchard b O.level ∧
      ∀ z ∈ P, r.step z = 0 →
        ∃ i, X.special.gd.hull {z} ⊆ ptMap X.special.base ⁻¹' (b i).canopy O.level

class EndsAPI (S : Shape R) : Prop where
  choose {O : Layer S} [NeZero O.level] (X : Farm O) {d : ℕ} :
    Charted X.special.space →
    DimLE X.special.space (S.overhead O.level + d) →
    ∃ r : X.Ladder, r.d = d ∧ r.Ends

namespace Loom
variable {B I : Type*} [LinearOrder I] {l : Lace X.special.gd B I} {w : Loom X B I}

def Roots (w : Loom X B I) {N : ℕ} (b : Fin N → Badge S (baseAlg R.k)) : Prop :=
  ∀ n, w.F.dim n = 0 → ∃ i, (w.proximity n).vanishing ⊆
    ptMap X.spIncl '' (ptMap X.special.base ⁻¹' (b i).canopy O.level)
lemma Works.orchard {r : X.Ladder} {a : X.Accent} (h : w.Works l r a)
    (e : r.Ends) :
    ∃ (N : ℕ) (b : Fin N → Badge S (baseAlg R.k)), Orchard b O.level ∧ w.Roots b := by
  obtain ⟨N,b,o,p⟩ := e _ (Set.finite_range w.root)
  refine ⟨N,b,o,fun n hn => ?_⟩
  obtain ⟨i,hi⟩ := p _ (Set.mem_range_self n) ((h.rank n).symm.trans hn)
  refine ⟨i, ?_⟩
  rw [h.center n]
  exact Set.image_mono hi

end Loom
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
