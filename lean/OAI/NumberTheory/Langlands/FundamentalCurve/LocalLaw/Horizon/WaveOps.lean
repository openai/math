module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Peak
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RowOps

/-!
# Wave operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma row_right (X : UDual G) {f : G → ℝ} (cf : Continuous f) (a : G) :
    row X (fun x => f (x*a)) = row X f * X.ρ a⁻¹ := by
  rw [row,row,← haar_cen_right a⁻¹, ← Mean.cen_mul_const]
  · exact Mean.cen_congr _ (fun x => by rw [inv_mul_cancel_right,map_mul,smul_mul_assoc])
  · exact (cf.comp (continuous_id.mul continuous_const)).smul (continuous_ρ X)

variable [T2Space G]

lemma row_swirl (X : UDual G) {f : G → ℝ} (cf : Continuous f) (m : Mean G) :
    row X (fun x => m.expect fun g => f (x*g)) = row X f * star (matrix X m) := by
  rw [row_expect X m (f:=fun g x => f (x*g)) (cf.comp (continuous_snd.mul continuous_fst))]
  simp only [row_right X cf, Mean.cen_const_mul, matrix_inv]

variable {S : UDual G → Prop} {d : UDual G → ℝ} {H : Set G}

lemma wave_expect {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (m : Mean Z) {f : Z → ℝ → G → ℝ} (h : ∀ z, Wave S d H (f z))
    (c : ∀ t, 0 < t → Continuous (fun p : Z × G => f p.1 t p.2)) :
    Wave S d H (fun t x => m.expect fun z => f z t x) := by
  have rc X t (ht : 0 < t) :
      row X (fun x => m.expect fun z => f z t x) = m.cen fun z => row X (f z t) :=
    row_expect X m (f:=fun z => f z t) (c t ht)
  have cx t (ht : 0 < t) : Continuous (fun x => m.expect fun z => f z t x) :=
    m.continuous_mean ((c t ht).comp continuous_swap)
  refine ⟨⟨fun ht => cx _ ht, fun X s t hs ht => ?_⟩,
    fun {t} ht => ⟨cx t ht,fun X ne => ?_,fun a ha x =>
      m.congr (fun z => ((h z).safe ht).fixed a ha x)⟩⟩
  · rw [rc X s hs,rc X t (hs.trans_le ht),← Mean.cen_smul]
    exact m.cen_congr (fun z => (h z).decay X hs ht)
  · by_contra n
    rw [rc X t ht] at ne
    exact ne ((m.cen_congr fun z => by
      by_contra! nz
      exact n (((h z).safe ht).support X nz)).trans (m.cen_const _))

lemma Wave.swirl [RowPW G] {f : ℝ → G → ℝ} (h : Wave S d H f)
    {s u} (hs : 0 < s) (hu : 0 ≤ u) {m : Mean G}
    (hm : ∀ X, S X → matrix X m = Real.exp (-d X*u) • 1) :
    (fun x => m.expect fun g => f s (x*g)) = f (s+u) := by
  refine RowPW.ext (m.continuous_mean ((h.continuous hs).comp
    (continuous_fst.mul continuous_snd))) (h.continuous (by linarith)) (fun X => ?_)
  rw [row_swirl X (h.continuous hs), h.decay X hs (by linarith : s ≤ s+u), add_sub_cancel_left]
  by_cases n : row X (f s) = 0
  · simp [n]
  rw [hm X ((h.safe hs).support X n), star_smul, star_trivial, star_one, mul_smul_comm,
    mul_one]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
