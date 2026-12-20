module

public import OAI.NumberTheory.ShaFiniteness.FS.Flow
public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Defs
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Length
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Bound

/-!
# Local power response through tower links
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness

open Stage Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing.TLink

variable {X : TowerFam M} {x : Tower N}
variable {l : S.TLink X x}
variable {F : ∀ i, (X i).Flow} {F' : x.Flow}

theorem Join.shift {L : X.Lats} {L' : x.Lat} (h : l.Join L L')
    (maps : ∀ a, l.Maps l (fun i => (F i).act a) (F'.act a)) (t : ℝ) :
    l.Join (fun i => (F i).shift t (L i)) (F'.shift t L') := by
  obtain ⟨a,ha⟩ := ((maps t).bounded.sends h.bound h.bound).exists
  obtain ⟨b,hb⟩ := ((maps (-t)).bounded.sends h.bound h.bound).exists
  have bd : l.Bound (fun i => (F i).shift t (L i)) := by
    refine (h.bound.down (-b)).between (h.bound.down a) ?_
      (ha.mono fun i => (F i).shift_le.mpr)
    filter_upwards [hb] with i hi
    have hh := hi.down (-b)
    simp only [Lat.down_down, add_neg_cancel, Lat.down_zero] at hh
    exact fun _ hx => hh hx
  refine join_iff.mpr ⟨bd, le_antisymm ?_ ?_⟩
  · intro y hy
    exact (maps (-t)).sends bd.join h (.of_forall fun _ _ hy => hy) hy
  · exact F'.shift_le.mpr ((maps t).sends h bd.join (.of_forall fun i => (F i).sends_shift ..))

theorem reads_response
    (maps : ∀ a, l.Maps l (fun i => (F i).act a) (F'.act a))
    {U : X.Subs} (h : ∀ᶠ i in s.filter, (F i).Stable (U i))
    (h' : F'.Stable (l.sub U)) :
    s.Reads (fun i => (M i).unit * (F i).response (U i)) (N.unit * F'.response (l.sub U)) := by
  have e := l.join_root.reads_sub_idx (l.join_root.shift maps 1) U
  rw [F'.idx_shift_one h'] at e
  exact e.congr' (h.mono fun i hi => congrArg _ ((F i).idx_shift_one hi _))

end StagePortal.Swing.TLink

end OAI.NumberTheory.ShaFiniteness
