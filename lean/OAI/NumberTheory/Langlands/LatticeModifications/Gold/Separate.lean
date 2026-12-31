module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Kiosk
import OAI.NumberTheory.Langlands.Refund

/-! # Disjoint-support additivity -/

@[expose] public section

noncomputable section
open Set OAI.NumberTheory.Langlands.LatticeModifications.Wall OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold



theorem separate : Separate := by
  intro R S O M C d hd hc e f he hf h t L z
  simp only [Farm.Crop.delta, sub_zero,map_zero,map_smul]
  rw [← add_div,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let m (g : VDivR M.param) :=
    C.mass (List.replicate (C.dim-k) L ++ List.replicate k (L - z • M.cl g)) i
  have eq {g} (p : M.Portion (e+f) g) :
      (C.row i).eval g * m g = (C.row i).eval g * m (e+f) := by
    by_cases hn : (C.row i).eval g = 0
    · simp [hn]
    have hm := hd.mass_same p hc hn (fun _ : ℝ => L) id
      (List.replicate (C.dim-k) 0 ++ List.replicate k z)
    have : m g = m (e+f) := by simpa [m] using hm
    rw [this]
  have pe : M.Portion (e+f) e := ⟨he,by simpa, by simpa⟩
  have pf : M.Portion (e+f) f := ⟨hf,by simpa, by simpa using h.symm⟩
  simp only [smul_eq_mul,mul_assoc]
  rw [eq pe,eq pf,map_add]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
