/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Cell
public import OAI.NumberTheory.RankCircuits.Flags.Lift

/-!
# Flags on a grain
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G}

namespace NSA.Grain

theorem lineInt_cells (s : Grain G) (f : ℝˢ → G.R) (l : Legal f := by legal) :
    lineInt s.lo s.hi f = Scale.sum (fun i => lineInt (s.left i) (s.right i) f) := by
  classical
  layer t
  split
  · next h =>
      obtain ⟨i,hi⟩ := Inside.exists_has h
      refine (Scale.sum_spike i (f t)).symm.trans ?_
      focus_sum
      intro j
      split
      · next e => cases e; exact (ite_eq_left hi).symm
      · next e => exact (ite_eq_right (fun g => e (hi.unique g))).symm
  · next h =>
      focus_sum
      exact fun _ => (ite_eq_right (fun g => h (Has.inside g))).symm

theorem lineInt_step (s : Grain G) (f : ℝˢ → G.R) (g : s.cell → G.R)
    (e : ∀ i t, s.Has i t → f t = g i) (l : Legal f := by legal) :
    lineInt s.lo s.hi f = Scale.sum (fun i => s.mass i * g i) := by
  rw [lineInt_cells s f]
  congr 1; funext i
  rw [mass, ← lineInt_const (ma := s.left_mod i) (mb := s.right_mod i)
    (s.left_lt_right i).le]
  layer t
  split
  · exact e i t ‹_›
  · rfl

theorem sum_mass (s : Grain G) :
    Scale.sum s.mass = G.res s.hi - G.res s.lo := by
  simpa [lineInt_const s.lo_le_hi] using
    (s.lineInt_step (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)).symm

end NSA.Grain

namespace HX.Obj.Flag
variable {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj} {W : D.Obj}
variable {s : Grain G} {X X' : V.Flag} {Y : W.Flag}

theorem On.cell (hx : X.On s) {i : s.cell} {t} (h : s.Has i t) :
    X.cut t = X.cut (s.right i) := by
  rw [← h.ceil]
  exact (hx.ceil h.inside.2).symm

theorem On.ext (hx : X.On s) (hx' : X'.On s)
    (e : ∀ i, X.cut (s.right i) = X'.cut (s.right i)) : X = X' := by
  ext1 t
  rcases s.cases t with h | h | ⟨i,h⟩
  · rw [hx.low h,hx'.low h]
  · rw [hx.high h,hx'.high h]
  · rw [hx.cell h,hx'.cell h,e]

theorem On.cross (hx : X.On s) (hy : Y.On s)
    (h : V.Sub → W.Sub → G.R) (l : Legal h := by legal) :
    X.cross Y h =
      G.res s.lo * h ⊤ ⊤ - G.res s.hi * h ⊥ ⊥ +
      Scale.sum (fun i => s.mass i * h (X.cut (s.right i)) (Y.cut (s.right i))) := by
  rw [hx.within.cross hy.within s.lo_le_hi h]
  congr 1
  exact s.lineInt_step _ _ (fun _ _ e => by rw [hx.cell e,hy.cell e])

theorem On.lift (hx : X.On s)
    (h : V.Sub → G.R) (l : Legal h := by legal) :
    X.lift h =
      G.res s.lo * h ⊤ - G.res s.hi * h ⊥ +
      Scale.sum (fun i => s.mass i * h (X.cut (s.right i))) :=
  hx.cross hx (fun x _ => h x)

/-- Values on cells in antitone order. -/
def Nested (v : s.cell → V.Sub) : Prop :=
  ∀ i j, s.right i < s.right j → v j ≤ v i

variable (s) (v : s.cell → V.Sub)

open Classical in
def stepCuts (t : ℝˢ) : V.Sub :=
  if h : s.Inside t then v (s.cellAt t h) else if t ≤ s.lo then ⊤ else ⊥

@[legal] theorem legal_stepCuts : Legal (@stepCuts G κ C) := by unfold stepCuts; legal

theorem stepCuts_cell {t i} (h : s.Has i t) : stepCuts s v t = v i := by
  rw [stepCuts,dite_eq_left h.inside,h.cellAt]

theorem stepCuts_low {t} (h : t ≤ s.lo) : stepCuts s v t = ⊤ := by
  rw [stepCuts,dite_eq_right (by trop),ite_eq_left h]

theorem stepCuts_high {t} (h : s.hi < t) : stepCuts s v t = ⊥ := by
  rw [stepCuts,dite_eq_right (by trop),ite_eq_right (by trop [s.lo_le_hi])]

theorem stepCuts_grained (m : Nested v) : Grained (stepCuts s v) s where
  full h := stepCuts_low s v (h _ s.lo_mem)
  empty h := stepCuts_high s v (h _ s.hi_mem)
  le := by
    intro t u k
    rcases s.cases t with lo|hi|⟨i,h⟩
    · rw [stepCuts_low _ _ (k _ s.lo_mem lo)]; exact le_top
    · rw [stepCuts_high _ _ hi]; exact bot_le
    · have e := k _ (s.right_mem i) h.2
      rcases s.cases u with lo|hi|⟨j,g⟩
      · rw [stepCuts_low _ _ lo]; exact le_top
      · exact False.elim (not_le.mpr hi (e.trans (s.right_le_hi i)))
      · rw [stepCuts_cell _ _ h, stepCuts_cell _ _ g]
        rcases (g.mono (s.has_right i) e).lt_or_eq with r|r
        · exact m j i r
        · rw [s.right_injective r]

/-- Make the flag supported on s with given cell cuts v. -/
def steps (m : Nested v) (l : Legal v := by legal) :=
  make s (stepCuts s v) (stepCuts_grained s v m)

@[legal] theorem legal_steps : Legal (@steps G κ C) := by unfold steps; legal

theorem steps_on (m l) : (steps s v m l).On s := stepCuts_grained s v m

theorem steps_cell {t i m l} (h : s.Has i t) : (steps s v m l).cut t = v i :=
  stepCuts_cell s v h

@[simp] theorem steps_cut_right {i m l} : (steps s v m l).cut (s.right i) = v i :=
  steps_cell s v (s.has_right i)

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
