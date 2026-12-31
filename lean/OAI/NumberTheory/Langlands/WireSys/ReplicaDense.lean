module

public import OAI.NumberTheory.Langlands.WireSys.Sample
import OAI.NumberTheory.Langlands.WireSys.AttainedTest
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.Real.Lemmas

/-! A coarse descent bound suffices, on dense predicates. -/

public section
namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac
open Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y : C}

namespace Sample

lemma D_mk_le (a : S.Sample X) (h : 0 < S.mass Y) (p q : S.pred (X ⊗ₒ Y)) :
    a.D ⟨Y,h,p⟩ ≤ a.D ⟨Y,h,q⟩ + dist q p / S.mass Y := by
  simp only [D, replicaDist]
  refine (div_le_div_of_nonneg_right
    (dist_triangle _ (S.ten.cyl13 a.Y q) _) (mul_pos a.pos h).le).trans ?_
  rw [add_div, S.dist_cyl13, mul_comm (S.mass a.Y), mul_div_mul_right _ _ a.pos.ne']

lemma D_triangle (a b c : S.Sample X) : a.D c ≤ a.D b + b.D c := by
  rw [← D_prepend a c b.pos, ← D_append a b c.pos]
  simp only [append, prepend]
  refine (D_mk_le _ _ _ (S.ten.cyl12 _ b.p)).trans ?_
  rw [mass_tensor]
  exact le_rfl

lemma D_diag_mk_le (h : 0 < S.mass Y) (p q : S.pred (X ⊗ₒ Y)) :
    D ⟨Y,h,q⟩ ⟨Y,h,q⟩ ≤ D ⟨Y,h,p⟩ ⟨Y,h,p⟩ + 2 * (dist p q / S.mass Y) := by
  have hs := D_mk_le ⟨Y,h,q⟩ h q p
  rw [D_comm _ ⟨Y,h,p⟩] at hs
  linarith only [hs, D_mk_le ⟨Y,h,p⟩ h q p]

lemma err_le_mul_D_iff (a : S.Sample X) (x : S.pred X) (c : ℝ) :
    a.err x ≤ c * a.D a ↔
      dist (S.ten.cyl a.Y x) a.p * S.mass a.Y ≤ c * S.replicaDist a.p a.p := by
  rw [D, ← mul_div_assoc, le_div_iff₀ (mul_pos a.pos a.pos), err, ← mul_assoc,
    div_mul_cancel₀ _ a.pos.ne']

end Sample

open Sample

theorem Attained.of_bound [S.Complete] (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (X Y : C), 0 < S.mass Y → Dense
      {p : S.pred (X ⊗ₒ Y) | ∃ x, dist (S.ten.cyl Y x) p * S.mass Y ≤ c * S.replicaDist p p}) :
    S.Attained := by
  apply Sequential.attained
  intro X a ha
  obtain ⟨ε, -, hε, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have aux (s : S.Sample X) (n : ℕ) :
      ∃ x, s.err x ≤ c * (s.D s + 2 * ε n) + ε n := by
    obtain ⟨q, ⟨x, hx⟩, d⟩ := (h X s.Y s.pos).exists_dist_lt s.p (mul_pos (hε n) s.pos)
    let w : S.Sample X := ⟨_, s.pos, q⟩
    have hw : w.err x ≤ c * w.D w := (err_le_mul_D_iff ..).mpr hx
    have dq := (div_le_iff₀ s.pos).mpr d.le
    have hw' : w.D w ≤ s.D s + 2 * ε n :=
      (D_diag_mk_le s.pos s.p q).trans (add_le_add le_rfl (by gcongr))
    refine ⟨x, ?_⟩
    rw [← bare_D]
    refine (D_mk_le (bare x) s.pos s.p q).trans (add_le_add ?_ (by rwa [dist_comm]))
    rw [bare_D]
    exact hw.trans (mul_le_mul_of_nonneg_left hw' hc)
  choose x hx using fun n => aux (a n) n
  refine ha.exists_converges_of_approx x (squeeze_zero (fun _ => err_nonneg ..) hx ?_)
  simpa only [mul_zero, add_zero] using
    ((ha.diag.add (ht.const_mul 2)).const_mul c).add ht

end OAI.NumberTheory.Langlands.WireSys
