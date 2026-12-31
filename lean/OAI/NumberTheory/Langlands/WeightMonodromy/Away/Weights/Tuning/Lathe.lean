module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Tuning.Ballot
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.DiagramAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Profile
import OAI.NumberTheory.Langlands.Layout.Align
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Masks
import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Cut.View

/-!
# Turning vertical layers

Weight chart in a restriction diagram.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open Incidence Real Vertical Restr

namespace Tuning

variable (s : Tuning)

section

variable {G : Type} [Fintype G] (i : s.Row)

def twist (f : Equiv.Perm G) (j : s.Col) (z : s.Sites G (i,0)) : s.Sites G (i,j) :=
  (z.1, ⟨(f^j.val) ((s.U G (i,0)).label z), Finset.mem_univ _⟩)

lemma twist_zero (f : Equiv.Perm G) (z : s.Sites G (i,0)) :
    s.twist i f 0 z = z := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [twist, Meshed.label]

lemma seg_twist (f : Equiv.Perm G) (j : s.Col) (z : s.Sites G (i,0)) :
    (s.U G (i,j)).seg (s.twist i f j z) =
      ((s.U G (i,0)).seg z).shift (-((j.val : ℕ) * s.L)) := by
  simp only [Board.highAt, Meshed.seg, twist, U, Seg.shift, Schedule.y, timeAt,
    Fin.val_zero]
  push_cast
  congr 1 <;> ring

end

variable {C : Ac.{0}} [Abel C] [Measured C] {V A G : Type} [Fintype V] [Fintype A]

structure Lathe {W : World V A G} {D : Diagram C V A G} (d : Desk D W)
    (P : Route V G) (Reg : Finset G → Prop) (f : V → Equiv.Perm G) where
  works : Works D W id P Reg
  size : P.toScale = s.size
  hx : width d.x = s.size.H
  ha : W.degree d.a = s.size.d
  span : 1/16 ≤ W.span
  taps : d.d ≤ P.taps
  step (v) : 0 < d.d v → W.L v = s.L ∧ d.d v = s.size.d ∧ f v = W.frob v
  cut (i : s.Row) : Cut d
  num (i) : (cut i).n = s.layers s.T i

namespace Lathe

variable {s} {W : World V A G} {D : Diagram C V A G} {d : Desk D W}
    {P : Route V G} {Reg : Finset G → Prop} {f : V → Equiv.Perm G}
    (l : s.Lathe d P Reg f)

include l

lemma len_eq : len C d.X = 1 := by
  rw [d.valid.len_box d.width, max_eq_left d.degree, l.hx, l.ha]
  exact s.vol

variable [Fintype G] [Nonempty G]

lemma profile (b : s.ID) : Profile d id (s.U G b) where
  good := s.good G b
  uniform := l.works.routed.toUniformLabels
  fine i := ((s.quality G b).fine i).trans l.span
  sheet {v} h := (s.good G b).sheet_one
    ((s.span G b).trans (l.step v h).1.symm)
    (fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))

def chart : Chart d.X (s.Sites G) :=
  fun b => (l.profile b).survey.split.map Prod.snd

lemma polls {q : V → Nat.Primes} {t : Finset Nat.Primes}
    (bulk : s.Bulk P q t) (reg : Reg Finset.univ)
    {Data : Type} {ok : Sigma (s.Sites G) → Data → Nat.Primes → Prop} (store : G → Data)
    (tick : ∀ x g v, PNT.primes.L (q v) ∈ s.zone → P.frob v g = s.token x →
      ok x (store g) (q v)) :
    Polls s.L s.δ s.T l.chart ok := by
  have x : width d.x = P.H := by rw [l.size, l.hx]
  have a : W.degree d.a = P.d := by rw [l.size, l.ha]
  exact bulk.polls l.works.toRegular reg l.len_eq
    (l.works.incidence x a l.works.taps le_rfl l.works.taps le_rfl) l.chart
    (fun b => (l.profile b).le_vertex l.taps x) store tick

lemma slides (i : s.Row) {j : s.Col} (hj : j ≠ 0) :
    (l.cut i).Slides (l.profile (i,0)).survey (l.profile (i,j)).survey
      (fun v => s.twist i (f v) j) (min 1 (s.ε/56)) := by
  have t := s.tuned.tol
  refine (l.profile (i,0)).slides _ (l.profile (i,j)) _ (by positivity) (min_le_left ..)
    (by rw [horiz, horiz]) ?_ ?_
  · intro v hv
    obtain ⟨e,_,eq⟩ := l.step v hv
    rw [e, eq]
    refine ⟨s.hL.le, j.val, (Fin.pos_of_ne_zero hj), fun z =>
      ⟨s.seg_twist .., fun g => ?_⟩⟩
    exact ((W.frob v)^j.val).injective.eq_iff
  · intro v hv
    obtain ⟨e,g,_⟩ := l.step v hv
    rw [e, g, Cut.step, l.num, l.hx,
      show (s.U G (i,0)).highOrd s.size.H = _ from s.highOrd G (i,0)]
    exact s.tuned.layers.thin (i,j)

theorem vertical {run : ∀ i : s.Row, (∀ j, s.Sites G (i,j)) → Prop}
    (h : ∀ i v z, run i (fun j => s.twist i (f v) j z)) :
    Vertical s.ε l.chart run := by
  intro i
  let S (b : s.ID) := (l.cut i).view (l.profile b).survey
  refine ⟨_, (l.cut i).grade, fun b => (S b).map Prod.snd,
    _, inferInstance, S (i,0), fun p j => s.twist i (f p.1) j p.2, ?_, ?_, fun p => h i _ _, ?_⟩
  · exact fun b _ k => ((l.cut i).blockwise (l.profile b).survey k).map Prod.snd
  · intro b hb
    have upper := l.works.upper
    rw [l.size] at upper
    refine ((l.cut i).anchor ((l.profile b).anchor s.tuned.fit upper l.hx l.ha
      (s.highFit G b) (s.quality G b))).mono ?_
    rw [l.num, show (s.U G b).highOrd s.size.H = _ from s.highOrd G b]
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 56)).mp
      ((s.tuned.layers.anchor i b hb).trans (min_le_right ..))
  · intro j
    have r : (S (i,0)).layout.Refines (len C) (S (i,j)).layout
        (fun p => (p.1, s.twist i (f p.1) j p.2)) s.ε := by
      by_cases hj : j = 0
      · subst j
        simp only [twist_zero, Prod.mk.eta]
        exact Layout.Refines.refl s.tuned.tol.le
      refine ((l.slides i hj).refines).mono ?_
      rw [l.len_eq]
      linarith [s.tuned.tol, min_le_right (1:ℝ) (s.ε/56)]
    exact r.map Prod.snd

end Lathe
end Tuning

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
