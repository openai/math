module
public import OAI.NumberTheory.RankCircuits.Flags.Drop
public import OAI.NumberTheory.RankCircuits.Flags.Prox

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth Dynamo

variable {h g : Scale} {A : Arena h} {B : Arena g} {V : A.Obj} {W : B.Obj}

theorem Tracks.plus (_e : g ≤ h) {a b : h.R} {c d : g.R}
    (p : Tracks a c) (q : Tracks b d) :
    Tracks (a+b) (c+d) := by rtrop [_e]

theorem Tracks.mono_cmp (_e : g ≤ h) {a b : h.R} {c d : g.R}
    (p : Tracks a c) (q : Tracks b d) (l : a ≤ b) : c ≤ d := by rtrop [_e]


theorem Tracks.prod (_e : g ≤ h) {a b : h.R} {c d : g.R}
    (p : Tracks a c) (q : Tracks b d) :
    Tracks (a*b) (c*d) := by
  have m := g.res_mul p.mod q.mod
  rw [p.eq,q.eq] at m
  rtrop [_e,p.mod,q.mod]

theorem Tracks.sqr (e : g ≤ h) {a : h.R} {c : g.R}
    (p : Tracks a c) : Tracks (a^2) (c^2) := by
  rw [sq,sq]
  exact p.prod e p

theorem Tracks.half (_e : g ≤ h) {a : h.R} {c : g.R}
    (p : Tracks a c) : Tracks (a/2) (c/2) := by rtrop [_e]

theorem tracks_res (e : g ≤ h) {a} (m : g.Mod a) :
    Tracks (h.res a) (g.res a) := by rtrop [e]

theorem tracks_mean (e : g ≤ h) {a : Pin → h.R} {c : Pin → g.R}
    (w : Weights) (p : ∀ i, Tracks (a i) (c i)) :
    Tracks (w.E a) (w.E c) := by
  refine Tracks.plus e (Tracks.plus e ?_ ?_) ?_ <;>
    exact Tracks.prod e (tracks_res e (by trop)) (p _)

namespace Obj.Drop
variable (D : V.Drop W)

theorem track_fid (w : Weights) {X : Pin → V.Pt} {x : V.Pt}
    (p : ∀ i, (X i).Fits g) (t : x.Fits g) :
    Tracks (fid w X x) (fid w (fun i => D (X i)) (D x)) := by
  unfold fid
  exact Tracks.half D.le (tracks_mean D.le w fun i => (D.d t (p i)).sqr D.le)


end Obj.Drop

lemma Loss.fits_prox [A.BoxCompact] (_e : g ≤ h)
    (L : Loss V) (w : Weights) {X : Pin → V.Pt} (t : ∀ i, (X i).Fits g) :
    (L.prox w X).Fits g := by
  obtain ⟨a,_,_,u,v⟩ := (t .a).both (t .b)
  obtain ⟨b,m,h⟩ := t .c
  refine ⟨max a b, by rtrop, (L.stable w).box X ?_⟩
  intro i; cases i
  · exact u.mono (le_max_left ..)
  · exact v.mono (le_max_left ..)
  · exact h.mono (le_max_right ..)

end OAI.NumberTheory.RankCircuits.Arena
