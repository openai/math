module

public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.Sample
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.TripleWhisker
import OAI.NumberTheory.Langlands.RankPP.RankLip

/-!
# Propagation rules for descent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


variable {C : Ac} [Tensor C] {S : WireSys C} {X X' Y Y' Z : C}

/-- Uniform descent property for one pair of wires. -/
def Descends (S : WireSys C) (X Y : C) : Prop :=
  0 < S.mass Y → ∀ p : S.pred (X ⊗ₒ Y),
    ∃ x : S.pred X, dist (S.ten.cyl Y x) p * S.mass Y ≤ S.replicaDist p p

variable (S)

theorem replicaDist_map (f : Mor X X') (p : S.pred (X ⊗ₒ Y)) (q : S.pred (X ⊗ₒ Z)) :
    S.replicaDist (S.map (f ▷ₐ Y) p) (S.map (f ▷ₐ Z) q) ≤ S.replicaDist p q := by
  rw [replicaDist, S.ten.cyl12_map_wr, S.ten.cyl13_map_wr]
  exact S.dist_map ..

theorem replicaDist_pre (f : Mor X X') (p : S.pred (X' ⊗ₒ Y)) (q : S.pred (X' ⊗ₒ Z)) :
    S.replicaDist (S.pre (f ▷ₐ Y) p) (S.pre (f ▷ₐ Z) q) ≤ S.replicaDist p q := by
  rw [replicaDist, S.ten.cyl12_pre_wr, S.ten.cyl13_pre_wr]
  exact S.dist_pre ..

variable {S}
namespace Descends

theorem sub (h : S.Descends X Y) (f : Mor X' X) (hf : S.pre f ⊥ = ⊥) :
    S.Descends X' Y := by
  intro hy p
  obtain ⟨x,hx⟩ := h hy (S.map (f ▷ₐ Y) p)
  refine ⟨S.pre f x, le_trans ?_ (le_trans hx (S.replicaDist_map ..))⟩
  have he : S.pre (f ▷ₐ Y) (S.map (f ▷ₐ Y) p) = p := by
    apply S.pre_map_of_le
    rw [← S.ten.cyl_bot Y, ← S.ten.cyl_pre, hf, S.ten.cyl_bot]
    exact bot_le
  nth_rw 1 [← he]
  rw [S.ten.cyl_pre]
  exact mul_le_mul_of_nonneg_right (S.dist_pre ..) hy.le

theorem quot (h : S.Descends X Y) (f : Mor X X') (hf : S.map f ⊤ = ⊤) :
    S.Descends X' Y := by
  intro hy p
  obtain ⟨x,hx⟩ := h hy (S.pre (f ▷ₐ Y) p)
  refine ⟨S.map f x, le_trans ?_ (le_trans hx (S.replicaDist_pre ..))⟩
  have he : S.map (f ▷ₐ Y) (S.pre (f ▷ₐ Y) p) = p := by
    apply S.map_pre_of_le
    rw [← S.ten.cyl_top Y, ← S.ten.cyl_map, hf, S.ten.cyl_top]
    exact le_top
  nth_rw 1 [← he]
  rw [S.ten.cyl_map]
  exact mul_le_mul_of_nonneg_right (S.dist_map ..) hy.le

theorem via_iso (h : S.Descends X Y') (e : IsoA Y Y') : S.Descends X Y := by
  intro hy p
  rw [S.mass_iso e] at hy ⊢
  obtain ⟨x,hx⟩ := h hy (S.map (X ◁ₐ e.hom) p)
  rw [← S.ten.cyl_iso e, replicaDist_iso, replicaDist_comm, replicaDist_iso] at hx
  refine ⟨x, ?_⟩
  rw [← S.dist_map_hom ((tLeft X).iso e)]
  exact hx

theorem via_amp (h : S.Descends X (Y ⊗ₒ Z)) (hz : 0 < S.mass Z) :
    S.Descends X Y := by
  intro hy p
  obtain ⟨x,hx⟩ := h (by rw [mass_tensor]; exact mul_pos hy hz) (S.ten.cyl12 Z p)
  rw [replicaDist_cyl12, replicaDist_comm, replicaDist_cyl12, mass_tensor] at hx
  have e : S.ten.cyl (Y ⊗ₒ Z) x = S.ten.cyl12 Z (S.ten.cyl Y x) := (S.ten.cyl_assoc ..).symm
  rw [e, S.dist_cyl12, mul_mul_mul_comm, ← mul_assoc, mul_le_mul_iff_left₀ hz,
    mul_le_mul_iff_left₀ hz] at hx
  exact ⟨x,hx⟩

end Descends
end OAI.NumberTheory.Langlands.WireSys
