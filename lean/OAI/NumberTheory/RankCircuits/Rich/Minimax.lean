module
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA.StableMin

set_option autoImplicit false
variable {G : Scale}

private theorem boundary {n : ℕ} (p : Fin n → Prop) (h : 0 < n) :
    (∃ i, p i ∧ i.val = 0) ∨ (∃ i, ¬ p i ∧ i.val+1 = n) ∨
    (∃ i j, ¬ p i ∧ p j ∧ j.val = i.val+1) := by
  classical
  by_cases b : ∃ i, p i
  · obtain ⟨j,q,r⟩ := Finset.exists_min_image (Finset.univ.filter p) Fin.val
      (by simpa [Finset.Nonempty])
    simp at q r
    by_cases e : j.val = 0
    · exact .inl ⟨_,q,e⟩
    let i : Fin n := ⟨j.val-1,by omega⟩
    exact .inr (.inr ⟨i,j,fun f => by have : j.val ≤ j.val-1 := r i f; omega,q,by dsimp [i]; omega⟩)
  · exact .inr (.inl ⟨⟨n-1,by omega⟩,fun q => b ⟨_,q⟩,by dsimp; omega⟩)

theorem crossing {d : MeshIndex → G.R} (h : Legal d) :
    (∃ i, d i ≤ 0 ∧ G.probeDial i = 0) ∨
    (∃ i, 0 ≤ d i ∧ G.probeDial i = 1) ∨
    (∃ i j, 0 ≤ d i ∧ d j ≤ 0 ∧ G.probeDial i = G.probeDial j) := by
  obtain ⟨z,m,rfl⟩ := h.liftRes
  have s := horizonN_gt 0
  have : (∃ i, z i ≤ 0 ∧ meshWeight i = 0) ∨
      (∃ i, ¬ z i ≤ 0 ∧ meshWeight i+ horizonH⁻¹=1) ∨
      (∃ i j, ¬ z i ≤ 0 ∧ z j ≤ 0 ∧ meshWeight i + horizonH⁻¹ = meshWeight j) := by
    unfold MeshIndex meshWeight horizonH
    standardize with s
    have u : (0:ℝ) < _ := Nat.cast_pos.mpr s
    rcases boundary (fun i => z i ≤ 0) s with ⟨i,p,a⟩ | ⟨i,p,a⟩ | ⟨i,j,p,q,a⟩
    · exact .inl ⟨i,p,by simp [a]⟩
    · exact .inr (.inl ⟨i,p,by field_simp; exact_mod_cast a⟩)
    · exact .inr (.inr ⟨i,j,p,q,by field_simp; exact_mod_cast a.symm⟩)
  unfold Scale.probeDial Scale.res'
  rcases this with ⟨i,p,a⟩ | ⟨i,p,a⟩ | ⟨i,j,p,q,a⟩
  · left; use i; rtrop [m i]
  · right; left; use i; rtrop [not_le.mp p, m i,G.below]
  · right; right; use i,j; rtrop [not_le.mp p, m i,m j,G.below,meshWeight_bounds i,meshWeight_bounds j]

variable {α : Type*}

/-- Convexity relative to an arbitrary segment operation. -/
def JConv (w : G.R → α → α → α) (f : α → G.R) :=
  ∀ ⦃t⦄, 0 ≤ t → t ≤ 1 → ∀ x y, f (w t x y) ≤ (1-t)*f x + t*f y

private theorem ratio (x y : G.R) (a : 0 ≤ x) (b : y ≤ 0) :
    ∃ t : G.R, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*x+t*y = 0 := by
  rcases a.eq_or_lt with rfl|p
  · exact ⟨0,le_rfl,zero_le_one,by simp⟩
  have h : 0 < x-y := by linarith
  exact ⟨_,div_nonneg a h.le,(div_le_one h).mpr (by linarith),by field_simp; ring⟩

private theorem mix_le {t u v c : G.R} (h : 0 ≤ t) (k : t ≤ 1)
    (l : u ≤ c) (r : v ≤ c) : t*u + (1-t)*v ≤ c :=
  (add_le_add (mul_le_mul_of_nonneg_left l h)
    (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr k))).trans_eq (by ring)

/-- A pair of convex costs: minimizing all blends, find where costs
switch leader at a common blend (or stopped at edge); interpolate for
a minimizer of the max. -/
theorem segment_min {w : G.R → α → α → α} {f g : α → G.R}
    (hf : JConv w f) (hg : JConv w g)
    (x : MeshIndex → α) (h : Legal (fun i => f (x i) - g (x i)))
    (best : ∀ i y, G.probeDial i*f (x i) + (1-G.probeDial i)*g (x i) ≤
                    G.probeDial i*f y + (1-G.probeDial i)*g y) :
    ∃ i j k, ∀ z, max (f (w (G.probeDial k) (x i) (x j)))
                         (g (w (G.probeDial k) (x i) (x j))) ≤ max (f z) (g z) := by
  rcases crossing h with ⟨i,a,e⟩ | ⟨i,a,e⟩ | ⟨i,j,a,b,e⟩
  · use i,i,i
    rw [e]
    intro z
    apply LE.le.trans _ (le_max_right ..)
    apply max_le <;>
      linarith [hf (t:=0) le_rfl zero_le_one (x i) (x i),
        hg (t:=0) le_rfl zero_le_one (x i) (x i),best i z,
        show g (x i) ≤ g z from by simpa [e] using best i z]
  · use i,i,i
    rw [e]
    intro z
    apply LE.le.trans _ (le_max_left ..)
    apply max_le <;>
      linarith [hf (t:=1) zero_le_one le_rfl (x i) (x i),
        hg (t:=1) zero_le_one le_rfl (x i) (x i),
        show f (x i) ≤ f z from by simpa [e] using best i z]
  · obtain ⟨t,l,u,eq⟩ := ratio _ _ a b
    obtain ⟨k,ek⟩ := G.probeDial_surject l u
    use i,j,k
    intro z
    rw [ek]
    obtain ⟨c,d⟩ := G.probeDial_bounds j
    have hi := best i z
    rw [e] at hi
    apply LE.le.trans _ (mix_le c d (le_max_left (f z) _) (le_max_right ..))
    apply LE.le.trans _ (mix_le l u (best j z) hi)
    apply max_le
    · apply (hf l u ..).trans_eq
      linear_combination (1-G.probeDial j)*eq
    · apply (hg l u ..).trans_eq
      linear_combination -G.probeDial j*eq

end OAI.NumberTheory.RankCircuits.NSA.StableMin
