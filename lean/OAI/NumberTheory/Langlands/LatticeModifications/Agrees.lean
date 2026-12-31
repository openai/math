module

public import OAI.NumberTheory.Langlands.LatticeModifications.MerThrough
public import OAI.NumberTheory.Langlands.LatticeModifications.Match

/-!
# Agreement of products of gauges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n : ℕ} {E : Type} {δ : ℝ}

namespace Gauge

section

variable {R : Type} [NormedCommRing R] {x x' y y' : Gauge n E R} {d e r s : ℝ}

lemma agrees_map_isometry {S : Type} [NormedCommRing S]
    (f : R →+* S) (hf : ∀ a, ‖f a‖ = ‖a‖) :
    Agrees (map f x) (map f y) δ ↔ x.Agrees y δ := by
  rw [Agrees,Agrees,← map_inv,← map_inv]
  have key (x y : Gauge n E R) :
      MatFamily.Pole (matrix (map f x) - matrix (map f y)) (-δ) ↔
      MatFamily.Pole (matrix x - matrix y) (-δ) := by
    change (∀ e i j, ‖f (matrix x e i j) - f (matrix y e i j)‖ ≤ Real.exp _) ↔ _
    simp_rw [← map_sub,hf]; rfl
  rw [key,key]

variable [IsUltrametricDist R]

lemma Agrees.mul_right (hx : x.Agrees x' d) (py : y.Pole s) :
    Agrees (x*y) (x'*y) (d-s) := by
  rw [Agrees,mul_inv_rev,mul_inv_rev,map_mul,map_mul,map_mul,map_mul,← sub_mul,← mul_sub]
  exact ⟨(hx.1.mul py.1).mono (by linarith),(py.2.mul hx.2).mono (by linarith)⟩

lemma Agrees.mul_left (hy : y.Agrees y' e) (px : x.Pole r) :
    Agrees (x*y) (x*y') (e-r) := by
  simpa using (hy.inv.mul_right px.inv).inv

lemma Agrees.mul (hx : x.Agrees x' d) (hy : y.Agrees y' e)
    (px : x.Pole r) (py : y'.Pole s) (hδ : δ+s ≤ d) (hδ' : δ+r ≤ e) :
    Agrees (x*y) (x'*y') δ :=
  ((hy.mul_left px).mono (by linarith)).trans ((hx.mul_right py).mono (by linarith))

end
end Gauge

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

lemma Gauge.agrees_ofWB (x y : Gauge n E (WB p K)) :
    Agrees (map MF.ofWB x) (map MF.ofWB y) δ ↔ x.Agrees y δ :=
  agrees_map_isometry MF.ofWB MF.norm_ofWB

lemma Step.pole_diag (s : Step n E) (t : Tag p K) : (s.diag t.merZ).Pole 0 := by
  rw [← t.of_z, ← Step.map_diag]
  exact Gauge.pole_mf_of _

lemma Step.agrees_diag (s : Step n E) {t t' : Tag p K}
    (h : ‖t.mer - t'.mer‖ ≤ Real.exp (-δ)) :
    (s.diag t.merZ).Agrees (s.diag t'.merZ) δ := by
  rw [← t.of_z, ← t'.of_z, ← Step.map_diag, ← Step.map_diag,
    ← Gauge.congr_depth_iff_mer,Gauge.Congr,map_diag,map_diag]
  refine congrArg _ (Units.ext (Ideal.Quotient.eq.mpr ?_))
  change algebraMap _ _ t.α - algebraMap _ _ t'.α ∈ _
  rw [Tags.mem_depth_iff_mer,← map_sub,MF.of_algebraMap,MF.norm_ofWB,map_sub]
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications
