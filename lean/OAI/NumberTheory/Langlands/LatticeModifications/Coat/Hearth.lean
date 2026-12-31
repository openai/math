module

public import OAI.NumberTheory.Langlands.PorcelainRim
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kiosk
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Rims and squares of a turned kiosk

To present either cut of the turned square, annual payload cuts need
only agree in home Air. To present an arrow, raw operator factorizations
through a mount are needed only eventually.

This is used in EP/diagonal comparison before passage to a common air.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {H L : I → Heart}
  {m : Air U H} {n : Air U L} [Serre.Available.{0}]

section

variable {B : I → Bench} {e : ∀ i, (B i).Eye (H i)}
  {G : Type} [AddCommGroup G] {R : ∀ i, Graded (B i).N G} {p : Paper R}
  (v : Reel e m p n)

theorem Reel.rim_home (r : Strip e m) (b) :
    (v.q r).rim b = (v.rinse r).down (r.q.rim b) := by
  cases b
  · exact (v.plate r).hi.symm
  · exact (v.plate r).lo.symm

namespace Sleeve

variable (x : Sleeve e m)

theorem rim_home (b) :
    x.strip.q.rim b = x.base.q.pull (x.window.rim b) := by
  rw [x.q_eq]
  exact Sq.rim_seq _ _ _

theorem window_rim (b) :
    x.window.rim b = m.plan.sub x.base.obj fun i => (x.clip i).rim b := by
  cases b
  · exact ULPlan.sq_hi ..
  · exact ULPlan.sq_lo ..

/-- Given annual payload cuts representing the clip rim, the turned
rim is their pullback year by year, washed. -/
theorem rim_from (b) (s : ∀ i, Sb (x.base i).obj)
    (h : x.window.rim b = m.plan.sub x.base.obj s) :
    (v.q x.strip).rim b = n.plan.sub (v.ambient x.strip)
      fun i => (v.film i).wash _ ((x.base i).q.pull (s i)) := by
  rw [v.rim_home, x.rim_home, h]
  have eq : x.base.q.pull (m.plan.sub x.base.obj s) =
      m.plan.sub x.strip.ambient (fun i => (x.base i).q.pull (s i)) :=
    ULPlan.sq_pull ..
  rw [eq]
  exact (v.rinse x.strip).down_sub _

omit [Serre.Available] in
private theorem totalize {I : Type} {l : Filter I} {X : I → Type}
    (P Q : ∀ i, X i → Prop)
    (spare : ∀ i, ∃ a, P i a)
    (h : ∀ᶠ i in l, ∃ a, P i a ∧ Q i a) :
    ∃ a : ∀ i, X i, (∀ i, P i (a i)) ∧ ∀ᶠ i in l, Q i (a i) := by
  have aux (i) : ∃ a, P i a ∧ ((∃ b, P i b ∧ Q i b) → Q i a) := by
    by_cases e : ∃ b, P i b ∧ Q i b
    · obtain ⟨a,p,q⟩ := e
      exact ⟨a,p,fun _ => q⟩
    · obtain ⟨a,p⟩ := spare i
      exact ⟨a,p,fun k => (e k).elim⟩
  choose a p q using aux
  exact ⟨a,p,h.mono q⟩

end Sleeve

namespace Strip

variable (r s : Strip e m)

theorem plays (f : ∀ i, Mor (r i).obj (s i).obj)
    (a : ∀ i, Mor ((v.film i).v (r i).wire) ((v.film i).v (s i).wire))
    (h : ∀ᶠ i in U.f, ∃ c, (p.ink i).ok c ∧ (v.film i).sp c = a i ∧
      (r i).Fits (s i) c (f i)) :
    ∃ c, r.Good p s c ∧ r.Fits s c (m.plan.map _ _ f) ∧ v.edge r s c = n.plan.map _ _ a := by
  obtain ⟨c,ok,t⟩ := Sleeve.totalize
    (fun i c => (p.ink i).ok c)
    (fun i c => (v.film i).sp c = a i ∧ (r i).Fits (s i) c (f i))
    (fun i => ⟨0, (p.ink i).zero⟩) h
  refine ⟨c, ok, r.fits s c f (t.mono fun _ => And.right), ?_⟩
  apply ULPlan.map_congr_ae
  exact t.mono fun _ => And.left

theorem play (f : ∀ i, Mor (r i).obj (s i).obj)
    (a : ∀ i, Mor ((v.film i).v (r i).wire) ((v.film i).v (s i).wire))
    (h : ∀ᶠ i in U.f, ∃ c, (p.ink i).ok c ∧ (v.film i).sp c = a i ∧
      (r i).Fits (s i) c (f i)) :
    r.Visible p s (m.plan.map _ _ f) ∧
      (v.q r).Square (v.q s) (n.plan.map _ _ a) (v.map r s (m.plan.map _ _ f)) := by
  obtain ⟨c,ok,k,e⟩ := r.plays v s f a h
  rw [← e]
  exact ⟨⟨c,ok,k⟩, v.map_square ok k⟩

end Strip

namespace Sleeve

variable {x y : Sleeve e m} {f : x.Cells y} {g : Mor x.obj y.obj}

/-- Turned square from annual raw operator witnesses. -/
theorem Sends.play (w : x.Sends y f g)
    (a : ∀ i, Mor ((v.film i).v (x.base i).wire) ((v.film i).v (y.base i).wire))
    (h : ∀ᶠ i in U.f, ∃ c, (p.ink i).ok c ∧ (v.film i).sp c = a i ∧
      (x.base i).Fits (y.base i) c (f i)) :
    (v.q x.strip).Square (v.q y.strip)
      (n.plan.map (v.ambient x.strip) (v.ambient y.strip) a)
      (v.map _ _ g) := by
  obtain ⟨c,ok,k,e⟩ := x.base.plays v y.base f a h
  have edge : v.edge x.strip y.strip c =
      n.plan.map (v.ambient x.strip) (v.ambient y.strip) a := e
  rw [← edge]
  have fit : x.strip.Fits y.strip c g := by
    unfold Strip.Fits
    rw [x.q_eq, y.q_eq]
    exact Sq.Square.horiz k w
  exact v.map_square ok fit

end Sleeve
end

namespace Kiosk

open PIT

variable {D : Type} {M : Machine I} {e : ∀ i, (M.bench i).Eye (H i)}
  {p : Paper M.R} {k : Kiosk D e m p}
  (v : Reel e m p n)
  {x y : Sheet M.N D} {f : MX M x.box y.box}

noncomputable abbrev turnsIncl (k : Kiosk D e m p) (v : Reel e m p n) :
    AF (k.turns v).heart.C n.plan.cat :=
  (foyer n.plan.cat).incl

/-- Kiosk reader version. Also see `Sleeve.rim_from`, with sleeve
`k.sleeve x`, to present rims in this statement by annual cuts. -/
theorem License.play (w : k.License x y f)
    (a : ∀ i, Mor ((v.film i).v ((k.sleeve x).base i).wire)
      ((v.film i).v ((k.sleeve y).base i).wire))
    (h : ∀ᶠ i in U.f, ∃ c, (p.ink i).ok c ∧ (v.film i).sp c = a i ∧
      ((k.sleeve x).base i).Fits ((k.sleeve y).base i) c (k.cell x y f i)) :
    (v.q (k.strip x)).Square (v.q (k.strip y))
      (n.plan.map (v.ambient (k.strip x)) (v.ambient (k.strip y)) a)
      ((k.turnsIncl v).map ((k.turns v).map x y f)) :=
  w.sends.sends.play v a h
