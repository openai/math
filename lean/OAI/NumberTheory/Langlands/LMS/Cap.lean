module

public import OAI.NumberTheory.Langlands.BTBasic
public import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Order.IntermediateValue
import OAI.NumberTheory.Langlands.EN.EShift

/-!
# A capped comparison principle

Used to prove Lorenz comparison without passing to extensions with enough
shifts. Work with the minimization objective (already includes the quadratic
regularizer); allow infinite penalty.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Cap

open Set

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {ε : ℝ}

/-- Push y towards x from below, by at most ε. -/
def push (x y : X) (ε : ℝ) : X := (x ⊓ shift y ε) ⊔ y

private lemma inf (x y : X) (h : 0 ≤ ε) : (x ⊓ shift y ε) ⊓ y = x ⊓ y := by
  rw [inf_assoc, inf_of_le_right (le_shift y h)]

theorem sandwich (x y : X) (h : 0 ≤ ε) : push x y ε ∈ Icc y (shift y ε) :=
  ⟨le_sup_right, sup_le inf_le_right (le_shift y h)⟩

theorem moved (x y : X) (h : 0 ≤ ε) :
    rk (push x y ε) - rk y = gap x y - gap x (shift y ε) := by
  have e := rk_sup_add_rk_inf (x ⊓ shift y ε) y
  rw [inf _ _ h] at e
  unfold push gap
  linarith

private lemma near_min (f : ℝ → ℝ) (hf : ∀ s, 0 ≤ f s) {a : ℝ} (ha : 0 < a) :
    ∃ s, ∀ t, f s - f t ≤ a := by
  obtain ⟨s,hs⟩ := exists_lt_of_ciInf_lt (show iInf f < iInf f + a by linarith)
  refine ⟨s, fun t => ?_⟩
  linarith [ciInf_le (f := f) ⟨0, by rintro _ ⟨s,rfl⟩; exact hf s⟩ t]

/-- Tune the rank moved by the capped step. -/
theorem tune (x y : X) (h : 0 < ε) {a : ℝ} (ha : a ∈ Ioo 0 (BT.mass X)) :
    ∃ s, rk (push x (shift y s) ε) - rk (shift y s) = ε*a := by
  obtain ⟨u,hu⟩ := near_min (fun s => gap x (shift y s)) (fun _ => gap_nonneg ..)
    (mul_pos h ha.1)
  obtain ⟨v,hv⟩ := near_min (fun s => gap (shift y s) x) (fun _ => gap_nonneg ..)
    (mul_pos h (sub_pos.mpr ha.2))
  simp only [moved x _ h.le, shift_shift]
  have c := continuous_gap_shift x y
  refine intermediate_value_univ u (v-ε)
    (c.sub (c.comp' (continuous_id'.add continuous_const))) ⟨hu _, ?_⟩
  simp only [Pi.sub_apply, Pi.add_apply, sub_add_cancel]
  have k := gap_sub_gap_swap x (shift y (v-ε))
  have l := gap_sub_gap_swap x (shift y v)
  rw [rk_shift] at k l
  linear_combination hv (v-ε) - k + l

private lemma cancel {a : EReal} (ht : a ≠ ⊤) (hb : a ≠ ⊥) : AddLECancellable a := by
  rw [← EReal.coe_toReal ht hb]
  exact EReal.addLECancellable_coe _

/-- A capped push towards the minimizer saves at least ε times the residual
gap. Sort twice and exploit the slope across the band. -/
theorem gain (x y : X) (φ : X → EReal)
    (hs : ∀ p q, φ (p ⊔ q) + φ (p ⊓ q) ≤ φ p + φ q)
    (hm : ∀ p, φ x ≤ φ p) (ht : φ x ≠ ⊤) (hb : φ x ≠ ⊥)
    (h : 0 ≤ ε) (c : ℝ)
    (hε : ∀ p, φ (shift p (-ε)) = φ p + ↑(c - ε * rk p : ℝ)) :
    φ (push x y ε) + ↑(ε * gap x (shift y ε) : ℝ) ≤ φ y := by
  let u := x ⊓ y
  let v := x ⊓ shift y ε
  have e : shift x (-ε) ⊓ u = shift v (-ε) := by
    rw [shift_inf, shift_shift, add_neg_cancel, shift_zero]
    rw [← inf_assoc, inf_of_le_left (shift_le x (by linarith))]
  have k := (add_le_add (hm _) le_rfl).trans (hs (shift x (-ε)) u)
  rw [e, hε, hε, add_right_comm (φ x) (↑_ : EReal), add_assoc] at k
  replace k := (cancel ht hb).add_le_add_iff_left.mp k
  have l : φ v + ↑(ε * gap x (shift y ε) : ℝ) ≤ φ u := by
    apply (EReal.addLECancellable_coe (c-ε*rk x)).add_le_add_iff_right.mp
    rw [EN.add_coe_add]
    convert k using 3
    unfold gap v
    ring
  by_cases hy : φ y = ⊤
  · rw [hy]; exact le_top
  have ub : φ u ≠ ⊥ := (hb.bot_lt.trans_le (hm _)).ne'
  have ut : φ u ≠ ⊤ := by
    refine ((cancel ht hb).add_le_add_iff_left.mp
      ((add_le_add (hm _) le_rfl).trans (hs x y))).trans_lt (lt_top_iff_ne_top.mpr hy) |>.ne
  apply (cancel ut ub).add_le_add_iff_right.mp
  rw [add_right_comm]
  have s := hs v y
  rw [inf x y h] at s
  apply (add_le_add s le_rfl).trans
  rw [add_comm (φ v), add_assoc]
  exact add_le_add le_rfl l

structure Solves (φ : X → EReal) (x : X) : Prop where
  not_top : φ x ≠ ⊤
  not_bot : φ x ≠ ⊥
  min (p) : φ x ≤ φ p
  sort (p q) : φ (p ⊔ q) + φ (p ⊓ q) ≤ φ p + φ q
  slope (ε : ℝ) : ∃ c, ∀ p, φ (shift p (-ε)) = φ p + ↑(c - ε * rk p : ℝ)

variable {φ ψ : X → EReal} {x y : X}

theorem pressure (hx : Solves φ x) (hy : Solves ψ y)
    {g : X → ℝ} (hg : ∀ p, ψ p = φ p + ↑(g p))
    (h : 0 ≤ ε) (s : ℝ) :
    let u := shift y s
    let v := push x u ε
    ε * gap x (shift y (s + ε)) + s * (rk v - rk u) ≤ g v - g u := by
  intro u v
  obtain ⟨c,hc⟩ := hx.slope ε
  have k := gain _ u _ hx.sort hx.min hx.not_top hx.not_bot h c hc
  rw [shift_shift] at k
  obtain ⟨d,hd⟩ := hy.slope s
  let f (p : X) := g p + (d - s * rk p)
  have hf (p) : ψ (shift p (-s)) = φ p + ↑(f p) := by
    rw [hd, hg, EN.add_coe_add]
  have hu : ψ y = φ u + ↑(f u) := by simpa [u, shift_shift] using hf u
  have l : ε * gap x (shift y (s + ε)) ≤ f v - f u := by
    apply EReal.coe_le_coe_iff.mp
    apply (cancel hy.not_top hy.not_bot).add_le_add_iff_left.mp
    apply (add_le_add (hy.min (shift v (-s))) le_rfl).trans
    rw [hf, add_right_comm]
    apply (add_le_add k le_rfl).trans
    rw [hu, EN.add_coe_add, add_sub_cancel]
  unfold f at l
  linear_combination l

/-- Compare upper tails (via a Lorenz lower bound b and band estimate B).
The change of objective at a point is g. -/
theorem compare (hx : Solves φ x) (hy : Solves ψ y)
    {g : X → ℝ} (hg : ∀ p, ψ p = φ p + ↑(g p))
    {a : ℝ} (ha : a ∈ Ioo 0 (BT.mass X))
    {b B : ℝ}
    (hb : ∀ s, b ≤ gap x (shift y s) + s * a)
    (hB : ∀ u v ε, 0 < ε → v ∈ Icc u (shift u ε) → rk v - rk u = ε*a → g v - g u ≤ ε*B) :
    b ≤ B := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε := δ / a
  have h : 0 < ε := div_pos hδ ha.1
  obtain ⟨s,hs⟩ := tune x y h ha
  have k := (pressure hx hy hg h.le s).trans (hB _ _ ε h (sandwich _ _ h.le) hs)
  rw [hs] at k
  rw [← show ε * a = δ from div_mul_cancel₀ _ ha.1.ne']
  apply le_of_mul_le_mul_left _ h
  linear_combination k + ε * (hb (s + ε))

end OAI.NumberTheory.Langlands.LMS.Cap
