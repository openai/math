module

public import OAI.NumberTheory.Langlands.LatticeModifications.Thrust
public import OAI.NumberTheory.Langlands.LatticeModifications.WidenBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening.Hitch
import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Passport
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-!
# Marks back across width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG Lab Chord Collapse

namespace Playbill

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {B : Playbill M D ι} {L : Lab ι} {c : Seal.Mode}

lemma Thrust.wide [CanvasLaw] [PlayLaw] [Finite ι]
    {T : Bedplate L B.seeds} {u : Tilt B.edict.head.eff} {v : ι → ℝ}
    {r : ℝ} {θ} {a : Collapse.Mark ((B.scene L).sec c).C} {b : Collapse.Mark T.C}
    {d e}
    (h : ((B.scene L).bedplate c).Widening T r θ)
    (p : B.studio.Valid L d)
    (q : T.venue.P.Bench e) (k : T.venue.Seated c)
    (m : B.Thrust L c u v a)
    (n : Drives (Q := B.grove.graph) T.venue u T.gen v b) :
    a.BacksMap b θ := by
  have bench := p.bench c
  refine Thrust.backs p m ?_ (h.passport bench q) k q ?_
  · exact ⟨(h.passport bench q).safe, fun _ hz => hz⟩
  obtain ⟨X,s,x,-⟩ := m
  obtain ⟨Y,t,y,j⟩ := n
  exact ⟨Y,t,h.guides bench q s t x y,j⟩

end Playbill

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
