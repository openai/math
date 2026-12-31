module

public import OAI.NumberTheory.Langlands.Carmine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.AudibleTrip
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeAdjust

/-!
# Preserving full joins while lifting new raw badge
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set CategoryTheory AG Space

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle} {i : R.I} {a : TipData R.n R.E}
  {h : (r.tip i).info = some a} {X : Space R.k} {G : GD X} {l l' : ℕ∞}
  {f : X ⟶ S.atlas l} {f' : X ⟶ r.dst.atlas l'}
  {F : G.Map (S.gd l) f} {F' : G.Map (r.dst.gd l') f'} {e : EStamp G}

lemma Paint.join_badge {A : R.Alg} [PerfectRing A R.p]
    (hP : r.Paint h F F' e) (le : l' + 1 ≤ l) (x : X A)
    {b : Badge S A} (eq : b.low l = f.app x) :
    ∃ c : Badge r.dst A, c.low l' = f'.app x ∧ c.g = b.g ∧ r.Joins 0 b.data c.data := by
  obtain ⟨y,z,h₁,h₂,j⟩ := hP.joins x
  obtain ⟨z',j',hz⟩ := j.adjust (braced_zero r)
    (zero_lt_one.trans_le hP.one') le le_top (eq.trans h₁.symm)
  exact ⟨⟨z',b.g,fun i => (j'.mark_iff _ _).mp (b.mark i)⟩,hz.trans h₂,rfl,j'⟩

end Shape.Rattle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
