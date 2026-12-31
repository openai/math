module

public import OAI.NumberTheory.Langlands.BandPhase
public import OAI.NumberTheory.Langlands.Search.Geo
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Siting
import OAI.NumberTheory.Langlands.PhaseFold

/-!
# Siting at the anchor
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn

variable {G : Type}

public structure Sites (Θ B : Type) [Fintype Θ] (P : PhaseData G) where
  label : Θ × B → G
  center : Θ × B → ℝ
  apart : Pairwise (fun a b => P.L ≤ |center a - center b|)
  balance (b : Θ → B) {l r w : ℝ} (lr : l ≤ r) (len : r - l ≤ P.L) (hw : 0 ≤ w)
      (s : ℝ) (g : P.Row) :
    (∑ θ, P.fold ((Band.one (label (θ,b θ))
      (center (θ,b θ) + l) (center (θ,b θ) + r)).profile w) s g)
      ≤ (Fintype.card Θ * ((r-l) / (Nat.card G * P.L)) + 2) * w

open Classical

private lemma tsum_balance [Fintype G] {Θ B : Type} [Fintype Θ]
    {σ : Equiv.Perm G} {L : ℝ} (hL : 0 < L) (t : Siting Θ B σ L)
    (b : Θ → B) {l r w : ℝ} (lr : l ≤ r) (len : r-l ≤ L) (hw : 0 ≤ w) (s g) :
    (∑ θ, ((Band.one (t.label (θ,b θ)) (t.center (θ,b θ) + l)
         (t.center (θ,b θ) + r)).profile w).fold L σ s g)
      ≤ (Fintype.card Θ * ((r-l) / (Nat.card G * L)) + 2) * w := by
  let X (θ : Θ) := (Band.one (t.label (θ,b θ)) (t.center (θ,b θ) + l)
         (t.center (θ,b θ) + r)).profile w
  have hs := hasSum_sum (s := Finset.univ) fun θ _ =>
    ((X θ).fold_summable hL σ s g).hasSum
  refine le_of_tendsto' hs fun K => ?_
  rw [← mul_div_assoc, Nat.card_eq_fintype_card]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (t.balance b l r lr len s g K) hw)
  simp only [Finset.sum_mul,X,Band.profile_apply,Band.mem_one,max_eq_left hw,and_comm,
    ite_mul, one_mul,zero_mul]
  exact le_rfl

public theorem Sites.exists_left [Finite G] [Nonempty G] (Θ B : Type) [Fintype Θ]
    [Nonempty Θ] [Finite B] {P : PhaseData G} (h : P.Valid) (he : P.e = 1) (C : ℝ) :
    ∃ t : Sites Θ B P, ∀ i, t.center i ≤ C := by
  cases nonempty_fintype G
  cases nonempty_fintype B
  have hb := h.bijective_row he
  let e := Equiv.ofBijective P.row hb
  let σ : Equiv.Perm G := e.trans (P.step.trans e.symm)
  have hσ : ∀ g, P.row (σ g) = P.step (P.row g) :=
    fun _ => e.apply_symm_apply _
  obtain ⟨t,ht⟩ := Siting.exists_left Θ B σ h.L_pos C
  refine ⟨⟨t.label,t.center,t.apart,?_⟩,ht⟩
  intro b l r w lr len hw s g
  obtain ⟨g,rfl⟩ := h.row_surj g
  simp_rw [P.fold_row hb.injective σ hσ]
  exact tsum_balance h.L_pos t b lr len hw s g

@[expose] public section
noncomputable section
open Search

namespace Sites

variable {P : PhaseData G} {n : ℕ}

def A (P : PhaseData G) := Nat.card G * P.L

abbrev Lot (n : ℕ) (P : PhaseData G) := Sites (Θ n) (Fin (copies 0 n 0)) P

variable (t : Lot n P)

def rect (V : ℝ) (i : Lab 0 n 0) (x x' h : ℝ) :=
  (Band.one (t.label i) (t.center i + x * A P) (t.center i + x' * A P)).profile (h * V)

variable (hA : 0 < A P) (hlen : 2 * Geo.xMax n * A P ≤ P.L) {c V : ℝ}

include hA hlen

lemma rect_disjoint {i j : Lab 0 n 0} (hne : i ≠ j) {x x' h y y' k}
    (hx : Geo.RectOK n c x x' h) (hy : Geo.RectOK n c y y' k) :
    Disjoint (t.rect V i x x' h) (t.rect V j y y' k) := by
  refine Band.disjoint_profile (Band.disjoint_iff.mpr ?_) ..
  intro s g hs hs'
  obtain ⟨⟨a,b⟩,_⟩ := Band.mem_one.mp hs
  obtain ⟨⟨d,e⟩,_⟩ := Band.mem_one.mp hs'
  rcases le_abs.mp (t.apart hne) with hl|hl
  · linarith [mul_le_mul_of_nonneg_right hx.left hA.le,
      mul_le_mul_of_nonneg_right hy.right hA.le]
  · linarith [mul_le_mul_of_nonneg_right hy.left hA.le,
      mul_le_mul_of_nonneg_right hx.right hA.le]

private lemma charge (hv : 0 ≤ V)
    (j : Θ n → Lab 0 n 0) (hj : ∀ i, (j i).1 = i) {x x' h}
    (hx : Geo.RectOK n c x x' h) (s r) :
    (∑ i, P.fold (t.rect V (j i) x x' h) s r) ≤ Geo.charge n x x' h * V := by
  let b i := (j i).2
  simp_rw [show ∀ i, j i = (i,b i) from fun i => Prod.ext (hj i) rfl]
  have hw := mul_nonneg hx.nonneg hv
  have len : x' * A P - x * A P ≤ P.L := by
    rw [← sub_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith [hx.left,hx.right]) hA.le).trans hlen
  refine (t.balance b (by gcongr; exact hx.le) len hw s r).trans ?_
  rw [← sub_mul, ← A, mul_div_cancel_right₀ _ hA.ne', show Fintype.card (Θ n) = _ from
    Fintype.card_fin (N n ^ 3),Nat.cast_pow,
    Geo.charge,mul_assoc _ h]
  exact mul_le_mul_of_nonneg_right (by linarith) hw

lemma peak [Finite G] (hL : 0 < P.L) (hv : 0 ≤ V) {α : Type} [Fintype α]
    (x x' h : α → ℝ) (j : α × Θ n → Lab 0 n 0) (hj : ∀ z, (j z).1 = z.2)
    (hr : ∀ a, Geo.RectOK n c (x a) (x' a) (h a))
    (hc : (∑ a, Geo.charge n (x a) (x' a) (h a)) ≤ 1) (r) :
    P.peak (∑ z, t.rect V (j z) (x z.1) (x' z.1) (h z.1)) r ≤ V := by
  refine P.peak_le _ fun s => ?_
  rw [P.fold_sum hL, Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_of_le_one_left hv hc)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => charge t hA hlen hv _ (fun i => hj (a,i)) (hr a) s r

end Sites
end
end
end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
