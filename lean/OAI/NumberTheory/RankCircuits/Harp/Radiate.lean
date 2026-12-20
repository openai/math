/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Broadcast
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open ScaleSeq

theorem descend_through {g G : Scale} (hg : g ≤ G) {n : ℕˢ} (hn : g.Mod n)
    (f : ℕˢ → G.R) (h : ∀ i < n, f (i+1) ≤ₐ[g.v] f i) (lf : Legal f := by legal) :
    f n ≤ₐ[g.v] f 0 := by
  have := Scale.small_hFin hn
  have := Scale.small_hFin (hn.mono hg)
  have : (f n - f 0).val ≤ₐ[g.v] (0 : G.R) := by
    rw [← lf.sum_step]; vfocus_sum
    intro i
    rtrop only [h (hval i) (by standardize; exact i.isLt)]
  rtrop

variable {z} {s : Score z.E} {Z : Pin → z.Z.Pt}

theorem Broadcast.bottom (h : z.Broadcast s) (v : z.Venue gS Z) (w)
    {b} (p : Thin b) :
    (z.volume s 0).optimum w Z ≤ₐ[gS.v] (z.volume s b).optimum w Z := by
  have step {x y} (hx : Thin x) (hy : Thin y)
      (pay : x ≼ₐ[gS.v] y + (master z.E)⁻¹ ^ 2) :
      (z.volume s y).optimum w Z ≤ₐ[gS.v] (z.volume s x).optimum w Z := by
    apply Loss.optimum_le_of
    rtrop only [h hx hy pay v (z.mute_volume s x).refl.exposed w]
  let a := fun i => b / (octave z.E i : ℝˢ)^2
  have ha (i) : Thin (a i) := by unfold a; trop
  have e : a 0 = b := by
    unfold a; rw [octave_cast]; standardize; simp
  rw [← e]
  refine (step (ha (depthN z.E)) (by trop) ?_).trans ?_
  · unfold a; rw [octave_depth,master_cast]; trop
  · refine descend_through (by trop) (by trop)
      (fun i => (z.volume s (a i)).optimum w Z) (fun i _ => step (ha i) (ha (i+1)) ?_)
    unfold a; rw [octave_step]; trop

/-- Underspill onto the sparse band. -/
theorem thin_sparse (E : EC.Env) (f : ℝˢ → topS.R)
    (h : ∀ b, Thin b → f b ≤ₐ[gS.v] 0) {ε : gS.R} (p : 0 < ε)
    (lf : Legal f := by legal) :
    ∃ b, Sparse b ∧ f b ≤ topS.res ε.val := by
  let b (i) := (gS.v * (octave E i : ℝˢ))⁻¹
  have first : Sparse (b 0) := by
    unfold b; rw [octave_cast,show primeBase E ^ (0:ℕˢ) = 1 by standardize; simp, mul_one]
    trop
  have sparse (i) (hi : ¬Thin (b i)) : Sparse (b (i+1)) := by
    unfold b at *
    refine ⟨by trop,inv_anti₀ (by trop) (le_mul_of_one_le_right (by trop) (octave_pos ..)),?_⟩
    rw [octave_step]; trop
  obtain ⟨a,e⟩ := (show Legal (fun i : Rung E => f (b (hval i))) by legal).approxRes
  let t := ε.val / 2
  have hit (i : Rung E) (hi : Thin (b (hval i))) : a i ≤ t := by
    unfold t
    rtrop only [p,e i,h _ hi]
  obtain ⟨k,vk⟩ : ∃ k : Rung E, hval k = depthN E := by
    standardize; exact ⟨⟨_,Nat.lt_succ_self _⟩,rfl⟩
  have last := hit k (by unfold b; rw [vk,octave_depth,master_cast]; trop)
  obtain ⟨i,ai,hi⟩ : ∃ i, a i ≤ t ∧ (hval i=0 ∨ ∃ j, hval i = hval j+1 ∧ ¬ a j ≤ t) := by
    clear_value t; standardize with last
    let s := Finset.univ.filter (fun i => a i ≤ t)
    have ne : s.Nonempty := ⟨k, by simpa [s]⟩
    let i := s.min' ne
    refine ⟨i,by simpa [s] using s.min'_mem ne,?_⟩
    by_cases v : i.val = 0
    · exact .inl v
    let j : Fin _ := ⟨i.val-1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    refine .inr ⟨j,by unfold j; simp; omega, fun h => ?_⟩
    have le : i ≤ j := s.min'_le j (by simpa [s])
    change i.val ≤ i.val - 1 at le
    omega
  refine ⟨b (hval i),?_,?_⟩
  · rcases hi with v|⟨j,v,hj⟩ <;> rw [v]
    · exact first
    · exact sparse _ (mt (hit j) hj)
  unfold t at ai
  xrtrop +cash only [p,e i,ai]

/-- Sparse emission theorem. -/
theorem Broadcast.radiate (h : z.Broadcast s) (v : z.Venue gS Z) (w)
    {X} (eq : X = (z.volume s 0).prox w Z) {ε : gS.R} (p : 0 < ε) :
    ∃ b, Sparse b ∧
      z.volume s b X ≤ z.volume s 0 X + topS.res ε.val ∧
      (z.volume s 0).optimum w Z ≤ (z.volume s b).optimum w Z + topS.res ε.val := by
  let f := fun b => max (z.volume s b X - z.volume s 0 X)
    ((z.volume s 0).optimum w Z - (z.volume s b).optimum w Z)
  have a (b) (hb : Thin b) : f b ≤ₐ[gS.v] 0 := by
    unfold f; rw [eq]
    rtrop only [h.bottom v w hb,
      h (show Thin 0 by trop) hb (by trop) v (z.mute_volume s 0).refl.exposed w]
  obtain ⟨b,s,c⟩ := thin_sparse z.E f a p
  unfold f at c
  exact ⟨b,s, sub_le_iff_le_add'.mp (max_le_iff.mp c).1,
    sub_le_iff_le_add'.mp (max_le_iff.mp c).2⟩

end Archive
end OAI.NumberTheory.RankCircuits
