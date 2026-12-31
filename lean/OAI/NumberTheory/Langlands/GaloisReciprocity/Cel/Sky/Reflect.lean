module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

/-!
# Approximate outcome law
-/
@[expose] public section

noncomputable section

open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

variable {A : Amp} {I T : Type}
variable [Fintype I] [Fintype T] {r : Rig A I T} {P : Projection A I T}


lemma clash_pair (d : I → I → ℝ) {i j : I} {x y : I → Level A} (hx : Spots i x y) (hy : Spots j y x) :
    clash d x y = d i j * dif (x i) (y i) * dif (y j) (x j) := by
  unfold clash
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · intro k _ hk; rw [dif_zero _ _ (hy k hk), mul_zero]
  · simp
  · intro k _ hk; simp [dif_zero _ _ (hx k hk)]
  · simp

private lemma pairs [Nontrivial I] (m : (I → Level A) → (I → Level A) → Prop)
    (hp : ∀ x y i j, i ≠ j → Spots i x y → Spots j y x → m x y)
    (hs : ∀ x y, m x y → m y x)
    (ha : ∀ x y z, x ⊓ y ≤ z → z ≤ x → m z y → m x (z ⊔ y) → m x y) :
    ∀ x y, m x y := by
  let weak (s : Finset I) (x y : I → Level A) := ∀ i, i ∉ s → x i ≤ y i
  have h1 (t : Finset I) (h : ∀ x y i, Spots i x y → weak t y x → m x y)
      (x y) (hy : weak t y x) : m x y := by
    suffices ∀ s, weak s x y → m x y from this Finset.univ (by simp [weak])
    intro s
    induction s using Finset.induction generalizing y with

    | empty =>
      inhabit I
      exact fun hx => h x y default (fun i _ => hx i (by simp)) hy
    | @insert i s hi ih =>
      intro hx
      let z (k : I) := if k = i then x k else x k ⊓ y k
      have l : x ⊓ y ≤ z := by intro k; by_cases h : k = i <;> simp [z,h]
      have u : z ≤ x := by intro k; by_cases h : k = i <;> simp [z,h]
      refine ha x y z l u (h z y i ?_ ?_) (ih _ ?_ ?_)
      · intro k hk; simp [z,hk]
      · intro k hk
        exact (le_inf (hy k hk) le_rfl).trans (l k)
      · intro k hk; exact sup_le (u k) (hy k hk)
      · intro k hk
        by_cases e : k = i
        · simp [e,z]
        exact (hx k (by simp [e,hk])).trans le_sup_right
  have h2 (i : I) (x y) (hx : Spots i x y) : m x y := by
    apply hs
    refine h1 {i} ?_ _ _ (fun j hj => hx j (by simpa using hj))
    intro a b j hj h
    have hi : Spots i b a := fun k hk => h k (by simpa using hk)
    by_cases e : j = i
    · subst j
      obtain ⟨k,hk⟩ := exists_ne i
      rcases le_total (a i) (b i) with l|l
      · exact hp a b k i hk (fun t _ => if e : t = i then e ▸ l else hj t e) hi
      · exact hp a b i k hk.symm hj (fun t _ => if e : t = i then e ▸ l else hi t e)
    exact hp a b j i e hj hi
  exact fun _ _ => h1 Finset.univ (fun x y i hx _ => h2 i x y hx) _ _ (by simp [weak])

namespace ReadsArc

variable (h : ReadsArc r P)
include h

lemma gamma_swap (x y : I → Level A) : clash r.γ y x = clash r.γ x y := by
  rw [← h.cost_sum le_rfl, ← h.cost_sum le_rfl]
  exact Finset.sum_congr rfl (fun _ _ => swap ..)

lemma jump_top (o i) : P.jump o i ⊤ ⊥ = P.pace o (ping i ⊤) := by
  rw [Projection.jump, inf_bot_eq,
    show ping i (⊥ : Level A) = ⊥ by funext j; simp [ping],
    h.rate_zero, sub_zero]

/-- The finite reading theorem. No consistency across readings needed. -/
theorem reflects [Nontrivial I] : ∃ q, Reflects r P q := by
  inhabit I
  let p : I := default
  let q (o) := P.jump o p ⊤ ⊥ / (r.w * A.val)
  have hw := r.w_pos
  have hA := A.pos
  have hR := r.Rpos
  have hq (o) : 0 ≤ q o := div_nonneg (h.jump_nonneg ..) (by positivity)
  have eq (o) : P.jump o p ⊤ ⊥ = q o * (r.w * A.val) :=
    (div_mul_cancel₀ _ (by positivity)).symm
  have root (o i a b) :
      dif a b * (q o * r.w) ≤ r.R^2 * P.jump o i a b ∧
      P.jump o i a b ≤ r.R^2 * (dif a b * (q o * r.w)) := by
    have h1 := h.compare o p i ⊤ ⊥ a b
    have h2 := h.compare o i p a b ⊤ ⊥
    rw [top_dif, eq] at h1 h2
    constructor <;> apply le_of_mul_le_mul_left _ hA <;> linarith only [h1,h2]
  refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
  · unfold q
    rw [← Finset.sum_div]
    simp only [h.jump_top, h.rate_sum]
    simp [ping, apply_ite, hw.ne', hA.ne']
  · intro o pos hz
    have e := eq o
    have lt := mul_pos pos (mul_pos hw hA)
    rw [← e, h.jump_top, Projection.pace, Projection.f, hz, inf_bot_eq, Room.zero] at lt
    exact lt_irrefl _ lt
  · intro i t
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show r.R^2 ≤ r.R^3 from
      pow_le_pow_right₀ r.one_le (by decide)) (r.nonneg t))
    apply le_of_mul_le_mul_left _ (mul_pos hw hA)
    calc
      _ ≤ ∑ o, r.R^2 * (if o i = t then P.pace o (ping i ⊤) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun o _ => ?_)
        split
        · have l := (root o i ⊤ ⊥).1
          rw [top_dif, h.jump_top] at l
          linarith only [l]
        · simp
      _ = _ := by rw [← Finset.mul_sum, h.ping_part]; simp; ring
  · intro H hH
    have hh := r.long_pos.le.trans hH
    suffices ∀ o x y, q o * clash r.γ x y ≤ r.R^3 * P.cost H o x y ∧
        P.cost H o x y ≤ r.R^3 * (q o * clash r.γ x y) by
      intro x y
      dsimp only
      rw [h.actual_contact hh, Finset.mul_sum, Finset.mul_sum]
      exact ⟨Finset.sum_le_sum (fun _ _ => (this ..).1), Finset.sum_le_sum (fun _ _ => (this ..).2)⟩
    intro o
    apply pairs
    · intro x y i j hij hx hy
      rw [clash_pair _ hx hy]
      have ba := r.pos i j
      have dx := dif_nonneg (x i) (y i)
      have dy := dif_nonneg (y j) (x j)
      have qn := hq o
      obtain ⟨l,u⟩ := h.sharp hH o hij hx hy
      obtain ⟨jl,ju⟩ := root o i (x i) (y i)
      let c := q o * dif (x i) (y i) * dif (y j) (x j)
      let d := dif (y j) (x j) * (r.R*r.α i j)
      constructor
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by positivity))
        have e := mul_le_mul_of_nonneg_left (r.hi i j) (show 0 ≤ c by unfold c; positivity)
        have e' := mul_le_mul_of_nonneg_left jl (show 0 ≤ d by unfold d; positivity)
        unfold c at e; unfold d at e'
        linarith only [e,e']
      · have e := mul_le_mul_of_nonneg_left (r.lo i j)
          (show 0 ≤ r.R^3 * c by unfold c; positivity)
        have e' := mul_le_mul_of_nonneg_left ju (show 0 ≤ d by unfold d; positivity)
        unfold c at e; unfold d at e'
        linarith only [u,e,e']
    · intro x y hxy
      rw [h.gamma_swap, swap]
      exact hxy
    · intro x y z l u a b
      rw [← h.cost_chain hH o l u, ← clash_chain _ l u, mul_add, mul_add, mul_add]
      exact ⟨add_le_add a.1 b.1, add_le_add a.2 b.2⟩

end ReadsArc

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
