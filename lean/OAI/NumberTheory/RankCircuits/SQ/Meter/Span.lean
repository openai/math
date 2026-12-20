module

public import OAI.NumberTheory.RankCircuits.SQ.Meter.Beat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Meter

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096

structure Span (G : Scale) (a b : ℝˢ) : Prop where
  le : a ≤ b
  lo : G.Mod a
  hi : G.Mod b

namespace Span

variable {G : Scale} {a b : ℝˢ} (s : Span G a b)

abbrev measure := G.line a b s.lo s.hi
abbrev area := reval (G := G) s.measure

@[legal] theorem legal_area : Legal s.area := by unfold area; legal

theorem supp {t} (h : t ∈ HMeasure.supp s.measure) : a < t ∧ t ≤ b :=
  G.line_supp h

include s in theorem res_le : G.res a ≤ G.res b := by
  xrtrop only [s.le,s.lo,s.hi]

theorem area_const (x) : s.area (fun _ => x) = (G.res b-G.res a) * x :=
  lineInt_const s.le x

theorem area_id : s.area G.res = ((G.res b)^2-(G.res a)^2)/2 := by
  unfold area measure
  rw [Scale.reval_line_id,max_eq_left (sub_nonneg.mpr s.res_le)]
  ring

theorem congr (f g : ℝˢ → G.R)
    (h : ∀ t, a < t → t ≤ b → f t = g t)
    (lf : Legal f := by legal) (lg : Legal g := by legal) :
    s.area f = s.area g :=
  reval_congr (G := G) s.measure (f := f) (g := g) lf lg fun t ht => h t (s.supp ht).1 (s.supp ht).2

theorem mono (f g : ℝˢ → G.R)
    (h : ∀ t, a < t → t ≤ b → f t ≤ g t)
    (lf : Legal f := by legal) (lg : Legal g := by legal) :
    s.area f ≤ s.area g :=
  reval_mono_on (G := G) s.measure (f := f) (g := g) lf lg fun t ht =>
    h t (s.supp ht).1 (s.supp ht).2

theorem left {c} (p : Span G a c) (h : c ≤ b)
    (f : ℝˢ → G.R) (lf : Legal f := by legal) :
    s.area (fun t => if t ≤ c then f t else 0) = p.area f := by
  have e : p.area f = s.area (fun t => if a < t ∧ t ≤ c then f t else 0) :=
    G.reval_line_restrict _ _ _ _ le_rfl h (f := f) lf
  rw [e]
  exact s.congr _ _ (fun t lo _ => by simp only [lo,true_and])

def clip (_s : Span G a b) (t : ℝˢ) := max a (min b t)

@[legal] theorem legal_clip : Legal s.clip := by unfold clip; legal

theorem clip_mod (t) : G.Mod (s.clip t) := by
  unfold clip; xtrop only [s.lo,s.hi]

def clock (t) := G.res (s.clip t)

@[legal] theorem legal_clock : Legal s.clock :=
  Scale.legal_res_of_mod (by legal) s.clip_mod

theorem clip_eq {t} (l : a ≤ t) (h : t ≤ b) : s.clip t = t := by
  rw [clip,min_eq_right h,max_eq_right l]

theorem clock_eq {t} (l : a ≤ t) (h : t ≤ b) : s.clock t = G.res t := by
  rw [clock,s.clip_eq l h]

theorem clock_area (f : ℝˢ → G.R) (eq : ∀ t, a < t → t ≤ b → f t = G.res t) :
    s.area f = ((G.res b)^2-(G.res a)^2)/2 := by
  rw [← s.area_id]
  have r (g : ℝˢ → G.R) (e : ∀ t, a < t → t ≤ b → g t = G.res t) :
      heval s.measure (fun t => t) =ₐ[G.v] s.area g := by
    refine reval_approx_on s.measure (f := g) (g := fun t => t) ?_ ?_
    · legal
    intro t ht
    obtain ⟨l,h⟩ := s.supp ht
    rw [e t l h]; xrtrop only [s.lo,s.hi,l,h]
  xrtrop only [r f eq,r G.res (by intros; rfl)]

theorem hinge (x : G.R) :
    s.area (fun t => max (x-s.clock t) 0) =
      (max (x-G.res a) 0 ^ 2 - max (x-G.res b) 0 ^ 2)/2 := by
  let c := max a (min b x.val)
  have p : Span G a c := ⟨le_max_left ..,s.lo,by xtrop +zetaDelta only [s.lo,s.hi,x.mod]⟩
  have cb : c ≤ b := max_le s.le (min_le_left ..)
  have rc : G.res c = max (G.res a) (min (G.res b) x) := by
    xrtrop +zetaDelta only [s.lo,s.hi]
  rw [s.congr _ (fun t => if t ≤ c then x-s.clock t else 0) (by
    intro t lo hi; rw [s.clock_eq lo.le hi]; split <;> xrtrop +zetaDelta [s.lo,s.hi])]
  rw [s.left p cb (fun t => x-s.clock t)]
  have r : p.area (fun t => x-s.clock t) = p.area (fun _ => x) - p.area s.clock := by
    focus_sum; intro; rfl
  rw [r,p.area_const,p.clock_area _ (fun _ l h => s.clock_eq l.le (h.trans cb)),rc]
  cash only [s.res_le]

end Span

theorem Rail.span {G : Scale} {A η} (s : Rail G A η) : Span G (-A) A :=
  ⟨by cash only [s.wide],s.mod.neg,s.mod⟩

end OAI.NumberTheory.RankCircuits.SQ.Meter
