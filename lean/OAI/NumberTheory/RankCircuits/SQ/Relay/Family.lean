/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Relay.Open
public import OAI.NumberTheory.RankCircuits.Flags.GridCompact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}


/-- Sweep rail whose grid is the public mesh. -/
def pitchRail (k : Setup z) {A : ℝˢ} (h : k.Live A) : Rail z.G A (k.pitch A) :=
  Rail.line (k.pitch_spec h).1 k.ticks h.1 (k.pitch_width A)
    (by xtrop only [h]) (by xtrop only [k.pitch_spec h]) (by xtrop)

theorem pitchRail_grid {A : ℝˢ} (h : k.Live A) {m} :
    (k.pitchRail h).grid = k.mesh A m := rfl

theorem apart_cross {L H : Slot} (c : z.PoolCross L H) : L.Apart H ∧ H.Apart L := by
  have e : L.b ≤ H.a := by xtrop only [c.small]
  exact ⟨Or.inl e,Or.inr e⟩

namespace Sweep

variable (q : k.Sweep I)
variable [Soundness]

/-- Family of runs, with arbitrary fallback targets when off-grid. -/
theorem family {B : NSA.Obj.{0}} [Testable B] (T : B → q.Cards) (l : Legal T := by legal) :
    ∃ (u : B → q.Run) (d : B → I → q.game.D), Legal u ∧ Legal d ∧
      ∀ b, (u b).Select (d b) ∧
           ∀ i, (T b i).On (q.face i).grid → (u b).target i = T b i := by
  have face : Legal (fun i => (q.face i).grid) := legal_all _
  let v (b : B) (i : I) := Flag.repair (q.face i).grid ⟨(T b i).cut,(T b i).legal⟩
  obtain ⟨x,lx,tx⟩ := q.sheets v (fun _ _ => Flag.repair_on ..)
  obtain ⟨u,lu,xu⟩ := q.runs x
  obtain ⟨d,ld,sel⟩ := Run.select_family u
  refine ⟨u,d,lu,ld,fun b => ⟨sel b,fun i h => ?_⟩⟩
  rw [Run.target,xu,tx]; exact h.repair

theorem one_run (T : q.Cards) (h : ∀ i, (T i).On (q.face i).grid) :
    ∃ (u : q.Run) (d : I → q.game.D), u.Select d ∧ ∀ i, u.target i = T i := by
  obtain ⟨u,d,_,_,e⟩ := q.family (fun _ : fixed Unit => T)
  exact ⟨_,_,(e (std ())).1,fun i => (e (std ())).2 i (h i)⟩
end Sweep

end OAI.NumberTheory.RankCircuits.SQ.Setup
