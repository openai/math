module
public import OAI.NumberTheory.RankCircuits.MW.Average

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW
open NSA Tally Growth
set_option autoImplicit false
set_option synthInstance.maxSize 4096

structure Dial (G : Scale) where
  n : ℕˢ
  pos : 0 < n
  mod_n : G.Mod n

namespace Dial
variable {G : Scale} (d : Dial G)

@[internal] def cells := HFin d.n
@[internal] def points := HFin (d.n + 1)

instance : HFinite d.cells := inferInstanceAs (HFinite (HFin _))
instance : HFinite d.points := inferInstanceAs (HFinite (HFin _))

@[internal] def first : d.points := ★(0)
@[internal] def last : d.points := ★(Fin.last _)
@[internal] def left (i : d.cells) : d.points := ★(i.castSucc)
@[internal] def right (i : d.cells) : d.points := ★(i.succ)

instance : G.Small d.cells := Scale.small_hFin d.mod_n
instance : G.Small d.points := Scale.small_hFin (by push_cast; trop only [d.mod_n])

instance : Nonempty (d.cells.El) := by
  have := d.pos
  standardize with this
  exact ⟨⟨_,this⟩⟩

instance : Nonempty (d.points.El) := ⟨d.first⟩

@[internal] def idx (i : d.points) : ℝˢ := ★((i.val : ℝ))


@[simp] theorem card_cells : hcard d.cells = d.n := by standardize; simp
@[simp] theorem card_points : hcard d.points = d.n + 1 := by standardize; simp

theorem idx_bounds (i : d.points) : 0 ≤ d.idx i ∧ d.idx i ≤ d.n := by
  standardize
  constructor <;> cash

@[simp] theorem idx_first : d.idx d.first = 0 := by standardize; simp
@[simp] theorem idx_last : d.idx d.last = d.n := by standardize; simp
theorem idx_step (i : d.cells) : d.idx (d.right i) = d.idx (d.left i) + 1 := by
  standardize; simp

def N : G.R := G.res d.n
def tick (i : d.points) : G.R := G.res (d.idx i)

theorem mod_idx (i : d.points) : G.Mod (d.idx i) := by trop only [d.idx_bounds i,d.mod_n]

@[legal] theorem legal_tick : Legal d.tick := by
  change Legal (fun i => G.res' _ (d.mod_idx i))
  legal

theorem N_pos : 0 < d.N := by unfold N; simpa using G.small_card_pos d.cells
@[simp] theorem tick_first : d.tick d.first = 0 := by simp [tick]
@[simp] theorem tick_last : d.tick d.last = d.N := by simp [tick,N]
theorem tick_step (i : d.cells) : d.tick (d.right i) = d.tick (d.left i) + 1 := by
  unfold tick
  rtrop only [d.idx_step i,d.mod_idx (d.left i)]
theorem tick_mono {i j} (h : d.idx i ≤ d.idx j) : d.tick i ≤ d.tick j := by
  unfold tick; rtrop only [h,d.mod_idx i,d.mod_idx j]


theorem first_ne_last : d.first ≠ d.last := by
  intro e; have h := d.tick_first; rw [e,d.tick_last] at h; exact d.N_pos.ne' h

theorem sum_steps (f : d.points → G.R) (hf : Legal f := by legal) :
    Scale.sum (fun i => f (d.right i) - f (d.left i)) = f d.last - f d.first := by
  obtain ⟨g,h⟩ := hf.approxRes
  have t : hsum (fun i => g (d.right i) - g (d.left i)) = g d.last - g d.first := by
    standardize
    rw [FMeasure.eval_count, Finset.sum_sub_distrib]
    rw [show Fintype.ofFinite (Fin _) = Fin.fintype _ from Subsingleton.elim _ _]
    cash only [Fin.sum_univ_castSucc g, Fin.sum_univ_succ g]
  have a := Scale.sum_approx (f := fun i => f (d.right i) - f (d.left i))
    (g := fun i => g (d.right i) - g (d.left i)) (by legal)
    (fun i => by rtrop only [h (d.right i),h (d.left i)])
  rtrop only [a,t,h d.first,h d.last]

end Dial
end OAI.NumberTheory.RankCircuits.MW
