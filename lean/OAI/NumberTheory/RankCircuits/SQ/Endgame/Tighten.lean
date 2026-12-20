/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Reference
public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Settlement

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable [Soundness] [Tight]
variable (t : Tableau k I)


/-- Reserve released at a reference. -/
def release (i) (R : t.Flag i) :=
  t.vw i * (t.b * (R.nd (t.y i)).val ^ 2)

omit [Soundness] [Tight] in
theorem release_nn (i R) : 0 ≤ t.release i R := by unfold release; xtrop

namespace Study

variable {t} (s : t.Study)

theorem P_grid (i) : (s.P i).On t.game.tape.grid := s.u.answer_grid _ _

theorem C_eq (i) : s.C i = (t.game.circle (main i)).clamp (s.T i) (s.P i) := rfl

variable {R : t.Flags} (h : t.References R) (n : t.Checks s.T R)

include h n

theorem C_feasible (i) : (s.C i).On t.rangeRail.grid := by
  let m : Span z.G (-(t.r i)) (t.r i) := t.game.circle (main i)
  rw [C_eq]
  change (m.clamp (s.T i) (s.P i)).On _
  have a := s.P_box i
  have b := (n i).box (h i).box
  apply t.rangeRail.on
  · constructor
    · intro x low
      rw [Span.clamp, Flag.cut_sup,Flag.cut_inf,Span.upper,Flag.cut_shift,
        a.low (by xtrop +cash), b.low (by xtrop +cash),inf_idem,top_sup_eq]
    · intro x high
      rw [Span.clamp, Flag.cut_sup,Flag.cut_inf,Span.lower,Flag.cut_shift,
        a.high (by xtrop +cash), b.high (by xtrop +cash),bot_inf_eq,sup_idem]
  · intro x y e
    have tgrid := (s.target i).grid
    simp only [Span.clamp,Span.lower,Span.upper,Flag.cut_sup,Flag.cut_inf,Flag.cut_shift]
    rw [t.game.tape.equal (s.P_grid i) e,
      (t.game.face _).equal tgrid (e.shift (t.r_mark i)),
      (t.game.face _).equal tgrid (e.shift (t.r_mark i).neg)]

theorem recoil (i) :
    t.b * t.toll i (s.C i) ≲[t.ε ^ 2]
      t.b * t.toll i (R i) - t.b * ((R i).nd (t.y i)).val ^ 2 := by
  have a := (t.ladder i).recoil
    (show Span z.G (-(t.r i)) (t.r i) from t.game.circle (main i))
    (t.ladder_h i) (s.P i) (n i) (h i).box (t.valid.second.mainBox i)
    (by xtrop) (by xtrop) (t.ladder_cap i)
  change (t.ladder i).penalty (s.C i) (t.y i) ≤ _ at a
  unfold toll; xrtrop +cash only [a,s.P_near i]

theorem tightened (i) :
    t.gain i (s.T i) (R i) + t.release i (R i) ≲[t.ε ^ 2]
      t.gain i (s.T i) (s.C i) := by
  have b : price k t.lam (t.s i) (t.x i) (R i) + t.b * ((R i).nd (t.y i)).val ^ 2
      ≲[t.ε ^ 2] price k t.lam (t.s i) (t.x i) (s.C i) := by
    xtrop only [s.recoil h n i, (h i).compare _ (s.C_feasible h n i)]
  unfold gain release
  xtrop +cash only [b]

theorem net_release :
    t.net s.T R + (∑ i, t.release i (R i)) ≲[t.ε ^ 2] s.invoice := by
  unfold net invoice; focus_sum; exact s.tightened h n

theorem net_le : t.net s.T R ≲[t.ε ^ 2] s.invoice := by
  have lo : 0 ≤ ∑ i, t.release i (R i) :=
    Finset.sum_nonneg (fun i _ => t.release_nn i _)
  xtrop only [lo,s.net_release h n]

end Study

variable {t} {R : t.Flags}

theorem References.study (h : t.References R) : ∃ s : t.Study, s.T = R :=
  t.study (fun i => (h i).target)

theorem References.near (h : t.References R) (i) :
    ((R i).nd (t.y i)).val ≺ t.ε := by
  obtain ⟨s,e⟩ := h.study
  have a := s.net_release h (by rw [e]; exact t.checks_self R)
  rw [e,net_self,zero_add] at a
  have b : t.release i (R i) ≤ ∑ j, t.release j (R j) :=
    Finset.single_le_sum (f := fun j => t.release j (R j))
      (fun j _ => t.release_nn j _) (Finset.mem_univ i)
  have c : t.release i (R i) ≼ t.ε ^ 2 := by
    xtrop only [b,a,s.coarse_invoice,t.release_nn i (R i)]
  unfold release at c
  xtrop only [c]

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau
