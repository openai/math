module

public import OAI.NumberTheory.Transcendence.Curves.Paths.Monodromy

/-! # Marked points for meromorphic gates -/

@[expose] public noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}

abbrev poles (L : Line k) := L.poles (algebraMap k ℂ)
abbrev Base (L : Line k) := U (poles L)

/-- Finite sheets marked by permutations. Think: a sheet gives
identification from a reference label set to the local one. -/
structure Point (A : Cover L) (Z : Type u) where
  base : Base L
  mark : A.Fiber (algebraMap k ℂ) base → Perm Z

variable {A : Cover L} {Z : Type u}
namespace Point

abbrev z (p : Point A Z) : ℂ := p.base
abbrev Sheets (p : Point A Z) := A.Fiber (algebraMap k ℂ) p.z

def shift (p : Point A Z) (e : Perm Z) : Point A Z :=
  ⟨p.base, fun x => e * p.mark x⟩

def moveTo (p : Point A Z) (w : Base L) : Point A Z :=
  ⟨w, fun x => p.mark ((A.monodromy (direct p.base w)).symm x)⟩

def move (p : Point A Z) (w : ℂ) : Point A Z :=
  p.moveTo (toU _ w)

variable (p : Point A Z)

lemma ext {p q : Point A Z} (hz : p.z = q.z)
    (h : ∀ (x : p.Sheets) (y : q.Sheets), x.val = y.val → p.mark x = q.mark y) : p = q := by
  rcases p with ⟨a,f⟩; rcases q with ⟨b,g⟩
  obtain rfl : a = b := Subtype.ext hz
  obtain rfl : f = g := funext fun x => h x x rfl
  rfl

@[simp] lemma shift_z (e : Perm Z) : (p.shift e).z = p.z := rfl

lemma shift_move (w : ℂ) (e : Perm Z) :
    (p.shift e).move w = (p.move w).shift e := rfl

lemma move_coe (w : Base L) : p.move w = p.moveTo w := by simp [move]

lemma move_z {w : ℂ} (hw : w ∈ Base L) : (p.move w).z = w := coe_toU hw

@[simp] lemma move_self : p.move p.z = p := by
  rw [move_coe p p.base]
  simp [moveTo]

private lemma mul {v w : Base L}
    (he : (direct p.base v).trans (direct v w) = direct p.base w) :
    (p.moveTo v).moveTo w = p.moveTo w := by
  have h : A.monodromy (direct p.base w) =
      (A.monodromy (direct p.base v)).trans (A.monodromy (direct v w)) := by
    rw [← he]
    exact Equiv.ext (A.monodromy_trans _ _)
  simp only [moveTo, h]
  rfl

lemma move_move {v w : ℂ} {s : Set ℂ}
    (hs : Convex ℝ s) (hU : s ⊆ Base L) (hp : p.z ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    (p.move v).move w = p.move w :=
  p.mul (direct_trans hs hU hp (by rwa [coe_toU (hU hv)]) (by rwa [coe_toU (hU hw)]))

lemma eventually_move_move {w : ℂ} (h : segment ℝ p.z w ⊆ Base L) :
    ∀ᶠ t in 𝓝 w, (p.move w).move t = p.move t := by
  let y : Base L := ⟨w,h (right_mem_segment ..)⟩
  rw [p.move_coe y]
  exact ((tendsto_toU y).eventually
    (eventually_direct_trans (x := p.base) (y := y) h)).mono fun _ e => p.mul e
end Point

/-- Exhaustion by compact cores. -/
def Core (L : Line k) (H : ℝ) (z : ℂ) : Prop :=
  ‖z‖ ≤ Real.exp H ∧ ∀ x ∈ poles L, Real.exp (-H) ≤ dist z x

namespace Core
variable {H J : ℝ} {z w : ℂ}

lemma mono (h : Core L H z) (le : H ≤ J) : Core L J z :=
  ⟨h.1.trans (Real.exp_le_exp.mpr le),
    fun x hx => (Real.exp_le_exp.mpr (neg_le_neg le)).trans (h.2 x hx)⟩

lemma ball (h : Core L H z) : Metric.ball z (Real.exp (-H)) ⊆ Base L :=
  fun x hx bad => (h.2 x bad).not_gt (by rwa [Metric.mem_ball, dist_comm] at hx)

lemma mem (h : Core L H z) : z ∈ Base L := h.ball (Metric.mem_ball_self (Real.exp_pos _))

lemma near (h : Core L H z) (hH : 0 ≤ H) (hw : dist w z ≤ Real.exp (-(H+1))) :
    Core L (H+1) w := by
  have two : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  constructor
  · rw [Real.exp_add]
    have t : Real.exp (-(H+1)) ≤ Real.exp H := by gcongr; linarith
    nlinarith [h.1, show ‖w‖ ≤ dist w z + ‖z‖ by simpa using dist_triangle w z 0, Real.exp_pos H]
  · intro x hx
    have := h.2 x hx
    rw [show -H = -(H+1)+1 by ring, Real.exp_add] at this
    nlinarith [Real.exp_pos (-(H+1)), dist_triangle z w x, dist_comm w z]

lemma compact (L : Line k) (H : ℝ) : IsCompact {z | Core L H z} := by
  refine (isCompact_closedBall (0 : ℂ) (Real.exp H)).of_isClosed_subset ?_
    (fun z h => by simpa using h.1)
  simp only [Core, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const))

end Core
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
