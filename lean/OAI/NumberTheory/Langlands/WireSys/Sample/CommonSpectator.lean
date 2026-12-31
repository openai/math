module

public import OAI.NumberTheory.Langlands.WireSys.ReplicaDense
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Common spectator

A replica-Cauchy sample sequence can be realized using one common extension
of all spectators, exact descent through that spectator and ordinary
completeness. No coherent placements of spectators are needed.
-/

public section
namespace OAI.NumberTheory.Langlands.WireSys.Sample

open scoped Ac
open Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y : C}

private lemma dist_le (h : 0 < S.mass Y) (p q : S.pred (X ⊗ₒ Y)) :
    dist p q ≤ (D ⟨Y,h,p⟩ ⟨Y,h,q⟩ + D ⟨Y,h,q⟩ ⟨Y,h,q⟩) * S.mass Y := by
  simp only [D, replicaDist, ← add_div]
  rw [div_mul_eq_mul_div,
    mul_div_mul_right _ _ h.ne', le_div_iff₀ h, ← S.dist_cyl12, dist_comm (S.ten.cyl12 Y q)]
  exact dist_triangle ..

/-- Sample a has a rendering p using a fixed spectator Y, with all
replica comparisons unchanged. -/
lemma exists_render (h : 0 < S.mass Y) (a : S.Sample X)
    (ha : ∃ Z, Nonempty (IsoA (a.Y ⊗ₒ Z) Y)) :
    ∃ p, ∀ b : S.Sample X, b.D ⟨Y,h,p⟩ = b.D a := by
  obtain ⟨Z,⟨e⟩⟩ := ha
  have hm := S.mass_iso e
  rw [mass_tensor] at hm
  have hZ : 0 < S.mass Z := (mul_pos_iff_of_pos_left a.pos).mp (hm.symm ▸ h)
  refine ⟨S.map (X ◁ₐ e.hom) (S.ten.cyl12 _ a.p), fun b => ?_⟩
  dsimp only [D]
  rw [S.replicaDist_iso, S.replicaDist_cyl12, ← hm, ← mul_assoc,
    mul_div_mul_right _ _ hZ.ne']

lemma IsCauchy.realize {a : ℕ → S.Sample X} (ha : IsCauchy a)
    (h : 0 < S.mass Y) [CompleteSpace (S.pred (X ⊗ₒ Y))]
    (factor : ∀ n, ∃ Z, Nonempty (IsoA ((a n).Y ⊗ₒ Z) Y))
    (descent : ∀ p : S.pred (X ⊗ₒ Y), S.ten.cyl12 Y p = S.ten.cyl13 Y p →
      ∃ x, S.ten.cyl Y x = p) :
    ∃ x, Converges a x := by
  choose p hp using fun n => exists_render h (a n) (factor n)
  let b (n : ℕ) : S.Sample X := ⟨Y,h,p n⟩
  have hb : IsCauchy b := by
    refine ⟨ha.tendsto.congr (fun n => ?_)⟩
    unfold b
    rw [hp, D_comm _ (a n.2), D_comm (Sample.mk Y h (p n.1)) _, hp]
  have hc : CauchySeq p := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_le h (p n.1) (p n.2)) ?_
    simpa only [add_zero, zero_mul, Function.comp_apply, b] using
      (hb.tendsto.add (hb.diag.comp snd_top)).mul_const (S.mass Y)
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
  rw [tendsto_iff_dist_tendsto_zero] at hq
  have hd := hq.div_const (S.mass Y)
  rw [zero_div] at hd
  have hr : D ⟨Y,h,q⟩ ⟨Y,h,q⟩ ≤ 0 := by
    have he := hb.diag.add (hd.const_mul 2)
    rw [mul_zero, add_zero] at he
    exact ge_of_tendsto' he fun n => D_diag_mk_le h (p n) q
  dsimp only [D, replicaDist] at hr
  rw [div_le_iff₀ (mul_pos h h), zero_mul] at hr
  obtain ⟨x, hx⟩ := descent q (dist_eq_zero.mp (le_antisymm hr dist_nonneg))
  refine ⟨x, ⟨hd.congr fun n => ?_⟩⟩
  rw [← bare_D, ← hp n, bare_D, err, hx, dist_comm]

end OAI.NumberTheory.Langlands.WireSys.Sample
