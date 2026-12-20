module

public import OAI.NumberTheory.ShaFiniteness.Pad.Sample
import OAI.NumberTheory.RankCircuits.EC.Parameter
import OAI.NumberTheory.ShaFiniteness.Green.Defined

/-!
# Notation for distances, and equally-spaced samples
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

variable {E : Geo} {p : Nat.Primes} {e : Pad p} {P Q R : Pt} {r : ℝ}

/-- Our cluster radius. -/
def rad (p : Nat.Primes) : ℝ := (p.val : ℝ)⁻¹

lemma rad_pos (p) : 0 < rad p := inv_pos.mpr (Nat.cast_pos.mpr p.property.pos)

lemma rad_lt (p) : rad p < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)

lemma rad_sq (p) : rad p ^ 2 < rad p := by
  rw [sq]; exact mul_lt_of_lt_one_right (rad_pos _) (rad_lt _)

lemma rad_pow (p) (n : ℕ) : rad p ^ n ≤ 1 := pow_le_one₀ (rad_pos p).le (rad_lt p).le

/-- The finite-place distance. -/
def dst (E : Geo) (e : Pad p) (P Q) := E.rho (.fin e) (P - Q)

lemma dst_symm (E : Geo) (e : Pad p) (P Q) : dst E e P Q = dst E e Q P :=
  E.rho_sub_swap ..

@[simp] lemma dst_self (E : Geo) (e : Pad p) (P) : dst E e P P = 0 := by simp [dst]

lemma dst_nonneg (E : Geo) (e : Pad p) (P Q) : 0 ≤ dst E e P Q := E.rho_nonneg ..

lemma dst_one (E : Geo) (e : Pad p) (P Q) : dst E e P Q ≤ 1 := E.rho_le_one ..

lemma dst_triangle (E : Geo) (e : Pad p) (P Q R) :
    dst E e P R ≤ max (dst E e P Q) (dst E e Q R) := by
  simpa [dst] using E.rho_ultra (.fin e) (P-Q) (Q-R)

lemma dst_le (h : dst E e P Q ≤ r) (h' : dst E e Q R ≤ r) : dst E e P R ≤ r :=
  (dst_triangle ..).trans (max_le h h')

lemma dst_flip (h : dst E e P Q ≤ r) : dst E e Q P ≤ r := by rwa [dst_symm]

lemma dst_lt_flip (h : dst E e P Q < r) : dst E e Q P < r := by rwa [dst_symm]

lemma dst_far (h : dst E e P Q < dst E e Q R) :
    dst E e P R = dst E e Q R :=
  (dst_le h.le le_rfl).antisymm
    ((le_max_iff.mp (dst_triangle E e Q P R)).resolve_left (dst_lt_flip h).not_ge)

lemma dst_far_one (h : dst E e P Q < 1) (h' : dst E e Q R = 1) :
    dst E e P R = 1 := (dst_far (h.trans_eq h'.symm)).trans h'

/-- Points at pairwise distance 1/p on the disk of radius 1/p. -/
lemma samples (e : Pad p) {K : Amb} (hK : padQ e ≤ K)
    (hP : P ∈ Defined E K) {k : ℕ} (hk : k ≤ p.val) :
    ∃ x : Fin k → Pt, (∀ i, x i ∈ Defined E K) ∧
      (∀ i, dst E e (x i) P ≤ rad p) ∧
      Pairwise (fun i j => dst E e (x i) (x j) = rad p) := by
  obtain ⟨b, hb, hr⟩ := exists_depth E e 1 (by decide)
  rw [pow_one] at hr
  change E.rho (.fin e) b = rad p at hr
  refine ⟨fun i => P + i.val • b, fun i =>
    (Defined E K).add_mem hP ((Defined E K).nsmul_mem (Defined.mono hK hb) _), ?_, ?_⟩
  · intro i
    rw [dst, add_sub_cancel_left]
    exact (E.rho_nsmul_le ..).trans_eq hr
  have hh (i j : Fin k) (hij : j < i) :
      dst E e (P + i.val • b) (P + j.val • b) = rad p := by
    have hu : (World.fin e).v (((i.val - j.val : ℕ) : ℂ)) = 1 :=
      (World.v_nat_unit ..).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    rw [dst, add_sub_add_left_eq_sub, sub_eq_add_neg,
      ← sub_nsmul _ (Fin.le_def.mp hij.le),
      E.rho_unit _ (hr.trans_lt (rad_lt p)) hu, hr]
  intro i j h
  exact (lt_or_gt_of_ne h).elim (fun l => (dst_symm ..).trans (hh _ _ l)) (hh i j)

end Seed
end OAI.NumberTheory.ShaFiniteness
