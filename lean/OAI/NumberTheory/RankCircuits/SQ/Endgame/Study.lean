/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Targets
public import OAI.NumberTheory.RankCircuits.SQ.Metric

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable (t : Tableau k I)


/-- A run to probe with given targets, and choice of draws in its responses. -/
structure Study (t : Tableau k I) [Soundness] [Tight] where
  u : t.game.Run
  draw : pack I → t.game.game.D
  high (i) : t.Target i (u.target (main i))
  low (j) : t.Pose j (u.target (anchor j))
  select : u.Select draw

variable [Soundness] [Tight]

namespace Study

variable {t} (s : t.Study)

theorem paid : s.u.Paid := stack (fun i => (s.high i).paid) (fun j => (s.low j).paid)

/-- Main targets. -/
def T : t.Flags := fun i => s.u.target (main i)
/-- Anchor targets, rounded recoveries for `t.xa` and `t.ya`. -/
def D (j : Bool) : t.AN := s.u.target (anchor j)

theorem target (i) : t.Target i (s.T i) := s.high i
theorem pose (j) : t.Pose j (s.D j) := s.low j

/-- Global response. -/
def Z := s.u.Z
/-- Selected portraits in mains. -/
def P : t.Flags := fun i => s.u.roster s.draw (main i)
/-- Selected portraits in anchors. -/
def Pa (j : Bool) : t.AN := s.u.roster s.draw (anchor j)
/-- Replies in mains. -/
def C : t.Flags := fun i => s.u.reply (main i) (s.draw (main i))

theorem Z_box : s.Z.box (20*t.m.v) := s.u.box.mono (by rw [stop_eq]; xtrop +cash)
theorem P_box (i) : (s.P i).box (6*t.m.v) := s.u.answer_box _ _
theorem Pa_box (j) : (s.Pa j).box (20*t.m.v) :=
  (s.u.answer_box _ _).mono (by rw [stop_eq]; xtrop +cash)

theorem clean : k.CleanFlag t.game.cap s.Z := s.u.clean s.paid

theorem PP (i) : k.Portrait (t.s i) s.Z (s.P i) :=
  s.u.portrait s.paid (main i) _
theorem AP (j) : k.Portrait t.a s.Z (s.Pa j) :=
  s.u.portrait s.paid (anchor j) _

theorem C_move (i) : (s.C i).Nudged (s.T i) (t.r i) := s.u.reply_nudged (main i) _

theorem Z_fits : s.Z.Fits t.m := ⟨_,by xtrop,s.Z_box⟩
theorem P_fits (i) : (s.P i).Fits t.m := ⟨_,by xtrop,s.P_box i⟩
theorem Pa_fits (j) : (s.Pa j).Fits t.m := ⟨_,by xtrop,s.Pa_box j⟩
theorem C_fits (i) : (s.C i).Fits t.m := ⟨_,by xtrop,(s.C_move i).box (s.target i).box⟩

def ρ := (s.Z.nd t.Y).val

@[scoped trop_trigger ρ] theorem ρ_ok : 0 ≤ s.ρ ∧ t.m.Mod s.ρ := by
  rw [ρ]; xrtrop [s.Z_fits.nd t.Y_fits]

theorem main_h (i) :
    t.hd i (s.P i) (t.y i) ≤ₐ[t.m.v] s.ρ := by
  rw [Board.hd,ρ]; xrtrop only [(s.PP i).nd (t.good_f i) (t.valid.second.main i)]

theorem main_v (i) :
    ((s.P i).nd (t.y i)).val ≤ₐ[t.m.v] 2*s.ρ := by
  rw [ρ]; xrtrop only [(s.PP i).nd_le (t.good_f i) (t.valid.second.main i)]

theorem anchor_h (j) :
    ((z.weave t.a (s.Pa j)).nd (z.weave t.a t.ya)).val ≤ₐ[t.m.v] s.ρ := by
  rw [ρ]; xrtrop only [(s.AP j).nd t.good_anchor_f t.valid.second.anchor]

theorem anchor_v (j) : ((s.Pa j).nd t.ya).val ≤ₐ[t.m.v] 2*s.ρ := by
  rw [ρ]; xrtrop only [(s.AP j).nd_le t.good_anchor_f t.valid.second.anchor]

theorem C_paid (i) : k.PaidFlag (t.s i) (s.C i) :=
  s.u.reply_paid s.paid (main i) _

/-- Condition for the sharp bound in this study. -/
structure Sharp (δ : ℝˢ) (L : t.Flags) : Prop where
  ideal : t.Ideal t.ε t.y L
  echo : t.Echo k t.m t.ε t.lam t.b δ t.X t.Y t.y L
  near (i) : ((s.T i).nd (L i)).val ≺ t.ε

end Study

theorem study {T : t.Flags} (h : ∀ i, t.Target i (T i)) : ∃ s : t.Study, s.T = T := by
  choose D hd using t.pose
  let F : t.game.Cards := stack T D
  obtain ⟨u,d,sel,e⟩ := t.game.one_run F
    (stack (fun i => (h i).grid) (fun j => (hd j).grid))
  exact ⟨⟨u,d,(fun i => by rw [e]; exact h i),(fun j => by rw [e]; exact hd j),sel⟩,
    funext (fun i => e (main i))⟩

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau
