module
public import OAI.NumberTheory.RankCircuits.Rich.Arrive
public import OAI.NumberTheory.RankCircuits.Rich.Path
public import OAI.NumberTheory.RankCircuits.Rich.Box
public import OAI.NumberTheory.RankCircuits.Flags.Tariff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096
namespace Power
set_option autoImplicit false
variable {g : Scale} {A : Arena g}
variable {V : A.Obj}

private theorem select {S J : NSA.Obj} [Testable S] [Nonempty S] [Nonempty J]
    (f : S → J → g.R)
    (h : Reward (fun p : S ×ᵢ J => f (ifst p) (isnd p)))
    (C : g.R) (small : ∀ t : g.R, 0 < t → t < 1 → ∃ s, ∀ j, f s j ≤ C*t) :
    ∃ s, ∀ j, f s j ≤ 0 := by
  obtain ⟨r,w⟩ := Reward.which_max (f:=f) inferInstance h
  have l : Legal (fun s => -f s (r s)) := by
    let z (p : S ×ᵢ J) := f (ifst p) (isnd p)
    have : Legal z := h.legal
    simpa [z] using (show Legal (fun s => -z (ipair s (r s))) by legal)
  obtain ⟨s,k⟩ := l.exists_max
  exact ⟨s,fun j => le_by_small C fun t a b => by
    obtain ⟨u,e⟩ := small t a b
    linarith [w s j,k u,e (r u)]⟩

private theorem two (X Y Z : V.Pt) :
    X.d Z ^ 2 ≤ 2*(X.d Y ^ 2+Z.d Y ^ 2) := by
  rw [Z.d_comm Y]
  cash [X.d_triangle Y Z,X.d Y-Y.d Z]

variable {I : NSA.Obj.{3}}

/-- If a rich family of attempts works to arbitrary precision
uniformly, then one attempt works exactly. -/
theorem exactify (goal : I → V.Pt)
    (x : I ×ᵢ MeshIndex → V.Pt) (h : Richly x) (C : g.R) (p : 0 ≤ C)
    (k : ∀ i s, 0 < g.probeDial s →
      (x (ipair i s)).d (goal i) ^ 2 ≤ C*g.probeDial s) :
    Richly goal := by
  by_cases n : Nonempty I
  swap
  · rw [show goal = fun _ => 0 from funext fun i => (n ⟨i⟩).elim]
    rich
  have : Nonempty (I ×ᵢ MeshIndex) :=
    ⟨ipair n.some (Classical.ofNonempty)⟩
  let t := g.probeDial
  have : Petit t := Scale.legal_probeDial.petit
  let f s (j : I ×ᵢ MeshIndex) :=
    t (isnd j) * ((x (ipair (ifst j) s)).d (x j) ^ 2 - 2*C*t (isnd j))
  obtain ⟨s,e⟩ := select f (by unfold f; rich) (2*C) (by
    intro r a b
    obtain ⟨s,rfl⟩ := g.probeDial_surject a.le b.le
    refine ⟨s,fun j => ?_⟩
    unfold f t
    obtain ⟨l,u⟩ := g.probeDial_bounds (isnd j)
    rcases l.eq_or_lt with z|z
    · rw [← z,zero_mul]; positivity
    · have q := k (ifst j) (isnd j) z
      simp at q
      cash only [k (ifst j) s a, q,u,l,p,a,two (x (ipair (ifst j) s)) (goal (ifst j)) (x j)])
  have eq (i) : goal i = x (ipair i s) := by
    suffices (x (ipair i s)).d (goal i)^2 ≤ 0 by
      symm; rw [← Pt.d_eq_zero]; cash
    refine le_by_small (6*C) (fun r a b => ?_)
    obtain ⟨u,rfl⟩ := g.probeDial_surject a.le b.le
    have q := e (ipair i u)
    simp [f,t] at q
    have r := two (x (ipair i s)) (x (ipair i u)) (goal i)
    rw [(goal i).d_comm] at r
    cash only [q,k i u a,a,r]
  rw [funext eq]
  rich

abbrev Ball (V : A.Obj) (b : g.R) := {z : V.Pt // z.box b}

variable [A.BoxStock]

theorem minted (I : NSA.Obj.{3}) {b} (p : 0 ≤ b) :
    Minted (fun _ : I => Ball V b) :=
  minted_box_petit _ _ (by rich) (by rich) (fun _ => p)

/-- Realize a target richly if steps can contract towards it. -/
theorem refine_target (goal : I → V.Pt) {b} (p : 0 ≤ b) (C : g.R) (nn : 0 ≤ C)
    (step : ∀ (J : NSA.Obj.{3}) (u : J → I), IsInternal u →
      ∀ (t : J → g.R), Petit t → (∀ j, 0 ≤ t j ∧ t j ≤ 1) →
      ∀ (z : J → Ball V b), Richly z →
      ∃ w : J → Ball V b, Richly w ∧ ∀ j, 0 < t j →
        C*t j < (w j).1.d (goal (u j))^2 →
        (w j).1.d (goal (u j))^2 < (z j).1.d (goal (u j))^2) :
    Richly goal := by
  let t (i : I ×ᵢ MeshIndex) := g.probeDial (isnd i)
  let f (i : I ×ᵢ MeshIndex) (z : Ball V b) := z.1.d (goal (ifst i))^2
  obtain ⟨z,h,_,k⟩ := (minted (V:=V) (I ×ᵢ MeshIndex) p).path
    (fun _ => ⟨0,Pt.box_zero p⟩) (by rich)
    (fun i _ x y => 0 < t i → C*t i < f i y → f i y < f i x) (by
      intro J u a n _ x hx
      exact step J (fun j => ifst (u j)) (by rich) (fun j => t (u j))
        (by unfold t; rich) (fun _ => g.probeDial_bounds _) x hx)
  refine exactify goal (fun i => (z i horizonN).1) ?_ C nn ?_
  · have l : Richly (fun i => z i horizonN) := by
      simpa using h.pull (fun i => ipair i horizonN)
    rich
  suffices ∀ i, 0 < t i → f i (z i horizonN) ≤ C*t i by
    simpa [t,f] using (fun i s => this (ipair i s))
  intro i a
  have l : Legal (z i) := by
    let g (p : (I ×ᵢ MeshIndex) ×ᵢ fixed ℕ) := z (ifst p) (isnd p)
    have : Legal g := h.legal
    simpa [g] using (show Legal (fun n => g (ipair i n)) by legal)
  apply Legal.arrive (f:=fun n => f i (z i n)) _ _ (fun n => k i n a)
  unfold f
  generalize goal (ifst i) = Y
  legal

end Power
end OAI.NumberTheory.RankCircuits.Arena
