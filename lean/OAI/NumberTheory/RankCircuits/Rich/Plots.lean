module
public import OAI.NumberTheory.RankCircuits.Flags.Planes
public import OAI.NumberTheory.RankCircuits.Rich.Club
public import OAI.NumberTheory.RankCircuits.Rich.Supply
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096
variable {g : Scale} {A : Arena g}

namespace Pt

theorem bounded_large {I : NSA.Obj} {v : I → A.Obj} {x : ∀ i, (v i).Pt}
    (lv : Legal v) (lx : Legal x) : ∃ b, 0 ≤ b ∧ ∀ i, (x i).box b := by
  by_contra! h
  have m (n : ℕ) : g.Mod (g.v ^ n) := g.mod_iff.mpr ⟨n, by rw [abs_of_nonneg (pow_nonneg (by trop) n)]⟩
  have (n : ℕ) : ∃ i, ¬(x i).box (g.res (g.v ^ n)) := h _ (by rtrop only [m n, pow_nonneg (show 0 ≤ g.v by trop) n])
  choose s hs using this
  obtain ⟨f,e⟩ := extend_seq s
  obtain ⟨b,_,hb⟩ := bounded (x := fun j : HFin horizonN => x (f (hval j))) (by legal) (by legal)
  obtain ⟨n,k⟩ := g.mod_iff.mp (show g.Mod b.val by trop)
  -- As in Saturation.idx_std.
  obtain ⟨j,hj⟩ : ∃ j : HFin horizonN, hval j = std n := by
    have p := horizonN_gt n
    standardize with p; exact ⟨⟨n,p⟩,rfl⟩
  have z := hb j
  rw [hj,e] at z
  exact hs n (z.mono (by rtrop only [m n, k]))

variable {I : NSA.Obj.{3}} {v : I → A.Obj}
    {x y : ∀ i, (v i).Pt} {t : I → g.R}

theorem petit_ambient (hx : Richly x) : Petit v := A.petit_ambient hx

@[rich] theorem rich_shift (hx : Richly x) (ht : Petit t) :
    Richly (fun i => (x i).shift (t i)) := by
  have := petit_ambient hx
  unfold shift; rich

@[rich] theorem rich_clip (hx : Richly x) (ht : Petit t) :
    Richly (fun i => (x i).clip (t i)) := by
  have := petit_ambient hx
  unfold clip; rich

@[rich] theorem rich_seg (hx : Richly x) (hy : Richly y) (ht : Petit t) :
    Richly (fun i => (x i).seg (y i) (t i)) := by unfold seg; rich

@[rich] theorem twoway_pair (hx : Richly x) (hy : Richly y) :
    TwoWay (fun i => (x i).pair (y i)) :=
  A.twoway_pairing hx hy

@[rich] theorem twoway_tr (hx : Richly x) :
    TwoWay (fun i => (x i).tr) := by
  have := petit_ambient hx
  unfold tr; rich

@[rich] theorem twoway_owe (hx : Richly x) (hy : Richly y) (ht : Petit t) :
    TwoWay (fun i => (x i).owe (y i) (t i)) := by unfold owe; rich

@[rich] theorem twoway_d₁ (hx : Richly x) (hy : Richly y) :
    TwoWay (fun i => (x i).d₁ (y i)) := by unfold d₁; rich

@[rich] theorem twoway_d_sq (hx : Richly x) (hy : Richly y) :
    TwoWay (fun i => (x i).d (y i)^2) := by
  simp only [d_sq_pair]; rich

@[rich] theorem twoway_norm_sq (hx : Richly x) :
    TwoWay (fun i => (x i).norm^2) := by
  have := petit_ambient hx
  unfold norm; rich

@[rich] theorem twoway_tail_sq (hx : Richly x) (hy : Richly y) (ht : Petit t) :
    TwoWay (fun i => (x i).tail (y i) (t i)^2) := by unfold tail; rich

end Pt

-- Auxiliary for Law upgrades.
def ptClub (A : Arena g) : Club (Σ v : A.Obj, v.Pt) where
  member y := Richly (fun i => (y i).2)
  empty := by
    intro I y e
    refine A.rich_petit ?_ ?_
    all_goals
      refine ⟨legal_fun fun P f _ => ?_, .all fun i => (e ⟨i⟩).elim⟩
      exact Space.empty _ (fun ⟨p⟩ => e ⟨f p⟩) _
  pull f h hf := h.pull f hf
  split {_ x} p := Richly.split (x := fun i => (x i).2) p

end OAI.NumberTheory.RankCircuits.Arena
