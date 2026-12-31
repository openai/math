module

import OAI.NumberTheory.Langlands.Price.Hrank
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Boxes
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Studio
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Stereo.Show
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Music.Hook
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Capacity
import Mathlib.Tactic.Linarith

/-! # Booking pp tests -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


open Filter
variable {O : Ore E} {tags : ℕ → Tags E.S} {clock : ℕ → ℕ} {p : ℝ}

lemma Loud.invite
    (l : Loud F p) (σ : h.Index) (ex : TriCat.Exact E.S)
    (res : Resolves O R.f (R.carry 1)) (cam : Cameras O F tags clock)
    {bw bu bv : Set (R.X 1).Act} (w : portable R bw) (u : portable R bu) (v : portable R bv)
    {n : ℕ} {ε η ρ : ℝ} (nn : 0 ≤ η) (lo : 0 < ρ)
    (pos : 0 < ε) (budget : BudgetPP n η ρ ε) :
    ∃ N, ∀ᶠ t in atTop, ∀ W ∈ bw, ∀ U ∈ bu, ∀ V ∈ bv, ∀
      (A : Blend R) (g : Prism R (E.L.obj A.val)),
      Printed R E (tags t) A g W U V (ε/3) →
      Performs F g n η ρ N (bits (clock t)) := by
  rcases ((lengthR R).nonneg F.B).eq_or_lt with b|b
  · refine ⟨0, Eventually.of_forall ?_⟩
    intro t W _ U _ V _ A g _ low _ spin

    exfalso
    have eq := F.length spin l.rect σ A (l.pos A)
    rw [←b,mul_zero] at eq
    rw [Route.H,Price.sine_H,←eq] at low
    exact lo.not_ge low
  have h : Stereo O F tags clock p := ⟨l,ex,res,cam,b⟩
  obtain ⟨q,k⟩ := h.score w u v n ε pos
  obtain ⟨N,room⟩ := room_pp lo b q
  refine ⟨N,?_⟩
  filter_upwards [k] with t hm W hw U hu V hv A g pr
  exact (hm W hw U hu V hv A g pr).performs l.pos room budget nn pos.le

lemma Prints.sell
    {s : Show R} {b ε : ℝ} (pr : Prints s E tags b ε)
    (l : Loud F p) (σ : h.Index) (ex : TriCat.Exact E.S)
    (res : Resolves O R.f (R.carry 1)) (cam : Cameras O F tags s.n) :
    Sellout s h P b ε := by
  obtain ⟨Z,z,f⟩ := pr
  refine ⟨Z,z,?_⟩
  intro n η ρ pos lo
  obtain ⟨μ,m,budget⟩ := budget_pp n pos lo
  obtain ⟨_,_,_,w,u,v,freq⟩ := f (μ/3) (by linarith)
  obtain ⟨N,bk⟩ := l.invite σ ex res cam w u v pos.le lo m budget
  refine ⟨N,?_⟩
  refine (freq.and_eventually bk).mono ?_
  rintro t ⟨⟨A,g,gl,sz,W,a,U,b,V,c,p⟩,i⟩
  exact ⟨E,F,A,g,gl,sz,i W a U b V c A g p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
