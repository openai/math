module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Charge
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Series
public import OAI.NumberTheory.Langlands.LatticeModifications.Discharge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex.Cord
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SectorPeak
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.TopDegree

/-! Algebra: series-cap expression for the charge. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Vol Finset PowerSeries

variable {ι : Type*} [Fintype ι] {d : ℕ}
variable {R T : Type*} [CommRing R] [Algebra ℝ R] [CommRing T] [Algebra ℝ T]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma coeff_of_inverse (n : ℕ) (x : R) {s : PowerSeries R}
    (h : s * (1 + C x * X) ^ (n+1) = 1) (k : ℕ) :
    coeff k s = tooth n k • x ^ k := by
  simpa [tooth,Nat.multichoose_eq,show n+1+k-1=n+k by omega,
    Algebra.smul_def] using ClockData.segre_coeff n x h k

lemma widthSeries_image (φ : R →ₐ[ℝ] T) (n : ι → ℕ) (w : ι → ℝ)
    (s : ι → PowerSeries R) :
    (widthSeries n w s).map φ.toRingHom =
      widthSeries n w (fun i => (s i).map φ.toRingHom) := by
  rw [widthSeries, map_prod, widthSeries]
  refine prod_congr rfl fun i _ => ?_
  ext
  simp [coeff_C_mul,coeff_rescale]

lemma area_seriesCap (n : ι → ℕ) (w : ι → ℝ) (s : ι → PowerSeries R)
    (e : ι → V) (F : StencilForm d V) (cord : V → R) (area : R →ₗ[ℝ] ℝ)
    (ht : ∀ l : List V, l.length = d → F.table l = area (l.map cord).prod)
    (hs : ∀ i k, coeff k (s i) = tooth (n i) k • cord (e i) ^ k)
    (x : V) (j : ℝ) :
    area (seriesCap (∑ i, n i) d (cord x) (widthSeries n w s) j) =
      charge n w e F x j := by
  classical
  rw [seriesCap_eq_expansion, map_expansion, charge]
  unfold expansion
  refine sum_congr rfl fun q hq => sum_congr rfl fun a ha => ?_
  congr 1
  rw [moment,ht]
  · simp only [List.map_append, List.map_replicate, List.prod_append,
      List.prod_replicate, prod_slots,hs]
    rw [Vol.prod_smul,dp,smul_mul_smul_comm,map_smul,smul_eq_mul]
  · rw [List.length_append,List.length_replicate,length_slots,
      (mem_piAntidiag.mp ha).1]
    exact Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hq))

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

end
end

/-! Codex charge is the series-cap expression of SectorPeak. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex

open _root_.CategoryTheory AG Space GD Ribbon Vol

variable {R : Roster} {S : Shape R} {c : S.Center}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]
variable [ChainOrientation R.p R.k R.n R.E] [Good (pt R.k)]

variable (P : c.Codex) (B : S.Batan)

lemma cord_xi (i) : P.cord B (xi S i, 0) = RA.pull P.f (B.X i) := by
  rw [cord, Finset.sum_eq_single i]
  · simp [(signed_xi S i).1]
  · intro j _ hij
    simp [(signed_xi S i).2 j hij]
  · simp

lemma pay_cap (f : Fan S) (v) (j) (F : StencilForm S.dim ((S.Panel → ℝ) × ℝ))
    (ht : ∀ l : List ((S.Panel → ℝ) × ℝ), l.length = S.dim →
      F.table l = P.area (l.map (P.cord B)).prod) :
    P.area (seriesCap S.dim S.dim (P.cord B v)
      ((B.eaves f).map (RA.pull P.f).toRingHom) j) =
    charge S.panelDim f.speed (fun i => (xi S i,0)) F v j := by
  rw [Batan.eaves,widthSeries_image]
  nth_rw 1 [← S.sum_panelDim]
  apply area_seriesCap _ _ _ _ _ _ _ ht
  intro i k
  rw [cord_xi,PowerSeries.coeff_map,coeff_of_inverse _ _ (B.segre i)]
  change RA.pull P.f (_ • _) = _
  rw [map_smul,map_pow]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex

end
end
