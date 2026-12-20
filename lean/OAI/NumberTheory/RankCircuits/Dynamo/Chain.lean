/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum
public import OAI.NumberTheory.RankCircuits.Dynamo.Maximum
public import OAI.NumberTheory.RankCircuits.Dynamo.Reach

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally

variable {α : Type*} {S : Space} [Law α S]
  {r : Rule α} {x : α} {c : ℝˢ}

/-- Reachability introduction by an absorbing network.
Third option allows "macro" edges, for composition along hyperfinite paths.
Drift at least 1 even then (harmless e.g. for composing single gates).
-/
theorem reach_absorb {I : Obj} [Testable I]
    (y : I → α) (b : I → ℝˢ) (ly : Legal y) (lb : Legal b)
    (bounds : ∀ i, 0 ≤ b i ∧ b i ≤ c)
    (step : ∀ i,
      Reach r x (b i) (y i) ∨
      (∃ (w : Weights) (u : Pin → I), r w (fun p => y (u p)) (y i) ∧
        w.avg (fun p => b (u p)) + 1 ≤ b i) ∨
      (∃ j, b j + 1 ≤ b i ∧ Reach r (y j) (b i - b j) (y i))) (i : I) :
    Reach r x c (y i) := by
  let A (z : α) := Reach r x c z ∨ ∃ j, Reach r (y j) (c - b j) z
  have mem j : A (y j) := .inr ⟨j,(Reach.self r _).mono (by trop [bounds j])⟩
  refine ⟨(bounds i).1.trans (bounds i).2, A, mem i, ?_⟩
  intro g m f ε s
  have bm i : g.Mod (b i) := by trop [bounds i]
  have s₁ := s.restrict (B:=Reach r x c) (fun _ => Or.inl)
  have s₂ j := s.restrict (B:=Reach r (y j) (c - b j)) (fun _ h => .inr ⟨j,h⟩)

  suffices along : ∀ j, (f (y j) - f x) - g.res (b j) * ε ≤ g.res (b j) * 0 by
    rintro z (h|⟨j,h⟩)
    · exact h.bound m s₁
    · have := h.bound (m.sub (bm j)) (s₂ j)
      rw [Scale.res_sub m (bm j)] at this
      cash only [this, along j]

  have lf : Legal (fun j => f (y j)) :=
    legal_fun fun _ z hz => s.legal.map (x := fun i => ⟨y (z i),mem _⟩) (ly.map hz)
  have lbr : Legal (fun j => g.res (b j)) := Scale.legal_res_of_mod lb bm
  refine absorb (fun j => (f (y j) - f x) - g.res (b j) * ε) _ (by legal) lbr 0 ?_ le_rfl
  intro k
  refine ⟨by rtrop [bounds k], ?_⟩
  rcases step k with h|⟨w,u,rul,d⟩|⟨j,d,h⟩
  · left
    have := h.bound (bm k)
      (s₁.restrict (fun _ r => r.mono (bounds k).2))
    cash only [this]
  · right
    have D : w.E (fun p => g.res (b (u p))) + 1 ≤ g.res (b k) := by
      rw [← w.res_avg (fun p => bm (u p))]
      have lo : 0 ≤ w.avg (fun p => b (u p)) := by
        focus_sum; exact fun _ => (bounds _).1
      rtrop only [d,lo,bm k]
    refine ⟨w,u,D,?_⟩
    have := s.step w _ _ (fun _ => mem _) (mem k) rul
    atom_sum
    cash only [this,D,s.nonneg]
  · right
    refine ⟨Weights.unary, fun _ => j, ?_, ?_⟩
    · rw [Weights.E_const]
      rtrop only [d,bm j,bm k]
    · rw [Weights.E_const]
      have := h.bound ((bm k).sub (bm j)) ((s₂ j).restrict
        (fun _ r => r.mono (by trop only [bounds k])))
      rw [Scale.res_sub (bm k) (bm j)] at this
      cash only [this]

theorem reach_by_seq (n : ℕˢ) (y : ℕˢ → α) (ly : Legal y)
    (hc : 1 ≤ c) (step : ∀ i, i < n → Reach r (y i) c (y (i+1))) :
    Reach r (y 0) ((n:ℝˢ) * c) (y n) := by
  by_cases t : Testable (HFin (n+1))
  swap
  · refine ⟨by trop,fun _ => True,trivial,?_⟩
    intro g m
    exfalso
    have := Scale.small_hFin (G:=g) (n:=n+1) (by rw [show ((n+1:ℕˢ):ℝˢ)=n+1 by standardize; simp]; trop)
    exact t (Scale.Small.testable g _)
  obtain ⟨last,e⟩ : ∃ last : HFin (n+1), n = hval last := by standardize; exact ⟨⟨_,by omega⟩,rfl⟩
  have : Reach r (y 0) ((n:ℝˢ)*c) (y (hval last)) := by
    refine reach_absorb (fun i => y (hval i)) (fun i => hval i * c) (by legal) (by legal) ?_ ?_ last
    · standardize with hc
      intro i
      have : i.val ≤ n := by omega
      constructor <;> cash
    intro i
    by_cases h : hval i = 0
    · left; rw [h]
      exact (Reach.self _ _).mono (by standardize; simp)
    obtain ⟨j,hj,v⟩ : ∃ j : HFin (n+1), hval j < n ∧ hval i = hval j + 1 := by
      standardize with h
      exact ⟨⟨i.val-1,by omega⟩, by dsimp; omega, by dsimp; omega⟩
    right; right
    refine ⟨j,?_⟩
    rw [v]
    exact ⟨by standardize with hc; cash, (step _ hj).mono (by standardize; cash)⟩
  rwa [← e] at this

end OAI.NumberTheory.RankCircuits.Dynamo
