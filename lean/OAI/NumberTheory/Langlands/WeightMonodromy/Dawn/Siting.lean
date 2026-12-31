module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp

/-!
# Phase-balanced siting

Payload centers can be placed arbitrarily far to the left. Each
stratum is assigned a phase (label in the fundamental domain and
center on a regular grid). Replicas occupy the same phase after
folding, but are on mutually separated real intervals.

For any template of short length, put one copy in each stratum using
any of its replicas. At any folded phase position, bound multiplicity
by the volume prediction plus a constant.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn

variable {G Θ B : Type} [Fintype G] [Fintype Θ] {σ : Equiv.Perm G} {L : ℝ}

open Classical in
public structure Siting (Θ B : Type) [Fintype Θ] (σ : Equiv.Perm G) (L : ℝ) where
  center : Θ × B → ℝ
  label : Θ × B → G
  apart : Pairwise (fun a b => L ≤ |center a - center b|)
  balance (b : Θ → B) (l r : ℝ) (lr : l ≤ r) (len : r - l ≤ L)
      (s : ℝ) (g : G) (K : Finset ℤ) :
    (∑ k ∈ K, ∑ θ, if (σ ^ k) g = label (θ,b θ) ∧
        s + k*L ∈ Set.Ico (center (θ,b θ) + l) (center (θ,b θ) + r)
      then (1 : ℝ) else 0) ≤ Fintype.card Θ * (r-l) / (Fintype.card G * L) + 2

noncomputable section
namespace Siting

open Classical

private lemma count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (z : α → ℤ) {l r : ℝ} (lr : l ≤ r)
    (h : ∀ x, p x → (z x : ℝ) ∈ Set.Ioc l r) (inj : Set.InjOn z {x | p x}) :
    (∑ x ∈ s, if p x then (1:ℝ) else 0) ≤ r-l+1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc
    _ ≤ ((Finset.Ioc ⌊l⌋ ⌊r⌋).card : ℝ) := by
      apply Nat.cast_le.mpr
      refine Finset.card_le_card_of_injOn z ?_ (inj.mono ?_)
      · intro x hx
        obtain ⟨hl,hr⟩ := h x (Finset.mem_filter.mp hx).2
        exact Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr hl, Int.le_floor.mpr hr⟩
      · exact fun _ hx => (Finset.mem_filter.mp hx).2
    _ ≤ _ := by
      rw [Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono lr)),
        Int.cast_sub]
      linarith [Int.floor_le r, Int.lt_floor_add_one l]

private lemma decode {H : ℕ} {i j : Fin H} {a b : ℤ}
    (e : (i.val : ℤ) + H * a = j.val + H * b) : i = j ∧ a = b := by
  have hH : (0:ℤ) ≤ H := by positivity
  have hi : (i.val : ℤ) < H := by omega
  have hj : (j.val : ℤ) < H := by omega
  rcases lt_trichotomy a b with h | h | h
  · have hh := mul_le_mul_of_nonneg_left (show a + 1 ≤ b from h) hH
    rw [mul_add, mul_one] at hh
    omega
  · subst b; exact ⟨Fin.ext (by omega),rfl⟩
  · have hh := mul_le_mul_of_nonneg_left (show b + 1 ≤ a from h) hH
    rw [mul_add, mul_one] at hh
    omega

variable {H : ℕ} (i : Θ ↪ Fin H × G)

private def x (L : ℝ) (i : Fin H) (m : ℤ) : ℝ :=
  L * (i.val / H + m)

omit [Fintype G] in
private lemma balance' (hL : 0 < L) (hH : (0:ℝ) < H)
    (m : Θ → ℤ) (l r : ℝ) (lr : l ≤ r)
    (s : ℝ) (g : G) (K : Finset ℤ) :
    (∑ k ∈ K, ∑ θ, if (σ ^ k) g = (σ ^ m θ) (i θ).2 ∧
        s + k*L ∈ Set.Ico (x L (i θ).1 (m θ) + l) (x L (i θ).1 (m θ) + r)
      then (1 : ℝ) else 0) ≤ (r-l) * (H / L) + 1 := by
  let p : ℤ × Θ → Prop := fun t => let k := t.1; let θ := t.2; (σ ^ k) g = (σ ^ m θ) (i θ).2 ∧
    s + k*L ∈ Set.Ico (x L (i θ).1 (m θ) + l) (x L (i θ).1 (m θ) + r)
  let : DecidablePred p := fun a => by unfold p; infer_instance
  let z : ℤ × Θ → ℤ := fun (k,θ) => (i θ).1.val + H * (m θ - k)
  change (∑ k ∈ K, ∑ θ, if p (k,θ) then (1 : ℝ) else 0) ≤ _
  rw [← Finset.sum_product K Finset.univ (fun a => if p a then (1 : ℝ) else 0),
    show r-l = (s-l)-(s-r) by ring, sub_mul]
  refine count _ _ z (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ?_ ?_
  · rintro ⟨k,θ⟩ ⟨_,h₁,h₂⟩
    dsimp only at h₁ h₂
    have he : (z (k,θ) : ℝ) = (x L (i θ).1 (m θ) - k * L) * (H / L) := by
      simp only [z, x]
      push_cast
      field_simp
      ring
    rw [he]
    exact ⟨mul_lt_mul_of_pos_right (by linarith) (by positivity),
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)⟩
  · have step {k : ℤ} {θ : Θ} (h : p (k,θ)) : (σ ^ (m θ - k)) (i θ).2 = g := by
      rw [show m θ - k = -k + m θ by abel, zpow_add, zpow_neg, Equiv.Perm.mul_apply,
        ← h.left]
      exact Equiv.symm_apply_apply ..
    rintro ⟨k,θ⟩ h ⟨k',θ'⟩ h' e
    dsimp only [z] at e
    obtain ⟨e₁,e₂⟩ := decode e
    have eq := step h
    rw [e₂] at eq
    have := i.injective (Prod.ext e₁ ((σ ^ _).injective (eq.trans (step h').symm)))
    subst θ'
    exact Prod.ext (by simpa using e₂) rfl

private lemma xbounds (hL : 0 < L) (hH : (0:ℝ) < H) (i : Fin H) (m : ℤ) :
    x L i m ∈ Set.Icc (L*m) (L*(m+1)) := by
  have hu : (i.val : ℝ) / H < 1 := (div_lt_one hH).mpr (by exact_mod_cast i.isLt)
  exact ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hL.le,
    mul_le_mul_of_nonneg_left (by linarith) hL.le⟩

public theorem exists_left (Θ B : Type) [Fintype Θ] [Fintype B]
    [Nonempty Θ] [Nonempty G] (σ : Equiv.Perm G) (hL : 0 < L) (C : ℝ) :
    ∃ s : Siting Θ B σ L, ∀ a, s.center a ≤ C := by
  let H := ⌈(Fintype.card Θ : ℝ) / Fintype.card G⌉₊
  have hG : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hΘ : (0:ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  have hH : (0:ℝ) < H := by unfold H; positivity
  have hj : Fintype.card Θ ≤ Fintype.card (Fin H × G) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast (div_le_iff₀ hG).mp
      (Nat.le_ceil ((Fintype.card Θ : ℝ) / Fintype.card G))
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hj
  let e := Fintype.equivFin (Θ × B)
  let m (a : Θ × B) := ⌊C/L⌋ - 1 - 2 * (e a).val
  let X (a : Θ × B) := x L (j a.1).1 (m a)
  have hX (a) : X a ∈ Set.Icc (L*m a) (L*(m a+1)) := xbounds hL hH _ _
  have sep {a b} (h : e a < e b) : L ≤ X a - X b := by
    have hm : (m b : ℝ) + 2 ≤ m a := by
      exact_mod_cast (show m b + 2 ≤ m a by unfold m; omega)
    linarith [(hX a).1,(hX b).2,mul_le_mul_of_nonneg_left hm hL.le]
  have hc (a) : X a ≤ C := by
    refine (hX a).2.trans ?_
    rw [mul_comm, ← le_div_iff₀ hL]
    refine le_trans ?_ (Int.floor_le _)
    exact_mod_cast (show m a + 1 ≤ ⌊C/L⌋ by unfold m; omega)
  refine ⟨⟨X, fun a => (σ ^ m a) (j a.1).2, ?_, ?_⟩, hc⟩
  · intro a b h
    rcases lt_or_gt_of_ne (e.injective.ne h) with h|h
    · exact (sep h).trans (le_abs_self _)
    · rw [abs_sub_comm]; exact (sep h).trans (le_abs_self _)
  · intro b l r lr len s g K
    refine (balance' (σ:=σ) j hL hH (fun θ => m (θ,b θ)) l r lr s g K).trans ?_
    have hu : (H:ℝ) < Fintype.card Θ / (Fintype.card G : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hi := mul_le_mul_of_nonneg_left hu.le (div_nonneg (sub_nonneg.mpr lr) hL.le)
    rw [← div_div]
    have hlen := (div_le_one hL).mpr len
    simp only [div_eq_mul_inv] at hi hlen ⊢
    linarith only [hi, hlen]

end Siting
end
end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
