module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BatanAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Series
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.TopDegree

/-! # Bare and contact area identities -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open _root_.CategoryTheory AG Space

variable {R : Roster} (S : Shape R)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [Good (pt R.k)] [ChernAPI R.k]

lemma Batan.area {S : Shape R} (B : S.Batan) (w : S.Panel → ℝ) :
    RA.area S.arenaOrient ((∑ j, w j • B.X j) ^ S.dim) =
      S.dim.factorial * ∏ j, w j ^ ((S.profile j.1).panelDim j.2) /
        ((S.profile j.1).panelDim j.2).factorial := by
  have h : (S.dim.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.dim.factorial_ne_zero
  apply mul_left_cancel₀ (inv_ne_zero h)
  rw [inv_mul_cancel_left₀ h,
    ← smul_eq_mul, ← map_smul]
  have e := ClockData.panel_top_class B.nil (a := fun _ => 0) (fun _ => Nat.zero_le _) w
    (m := S.dim) (by simp only [Nat.sub_zero]; rw [Fintype.sum_sigma]; rfl)
  simp only [pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at e
  rw [e, map_smul, B.top, smul_eq_mul, mul_one]

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Neutral.even_sum_get_dim {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {w : List (Step n E)} (h : Neutral σ w) :
    Even (∑ i, (w.get i).dim) := by
  have e := h (fun _ => 1) (fun _ => rfl)
  rw [Step.chargeSum, ← List.ofFn_get w, List.map_ofFn, List.sum_ofFn] at e
  simp only [Function.comp_apply, one_mul] at e
  have f (s : Step n E) : (s.dim : ZMod 2) = s.charge * (n - 1 : ZMod 2) := by
    have c : (s.charge : ZMod 2) = (s.rank : ZMod 2) := by
      rw [Step.charge]
      split
      · rw [Int.cast_neg, Int.cast_natCast]
        exact (by decide : ∀ x : ZMod 2, -x = x) _
      · rw [Int.cast_natCast]
    rw [Step.dim, Nat.cast_mul, Nat.cast_sub s.rank_le, c, mul_sub, mul_sub, mul_one,
      ← sq, ZMod.pow_card]
  rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
  simp_rw [f]
  rw [← Finset.sum_mul, ← Int.cast_sum, e, Int.cast_zero, zero_mul]

lemma Batan.area_signed {S : Shape R} (B : S.Batan) (w : S.Panel → ℝ) :
    RA.area S.arenaOrient ((∑ j, S.signed w j • B.X j) ^ S.dim) =
      S.dim.factorial * ∏ j, w j ^ ((S.profile j.1).panelDim j.2) /
        ((S.profile j.1).panelDim j.2).factorial := by
  rw [area, Finset.prod_div_distrib, Finset.prod_div_distrib,
    Fintype.prod_sigma, Fintype.prod_sigma (fun j => w j ^ _)]
  congr 2
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [signed_inl, signed_inr, Profile.panelDim_inl]
  simp_rw [neg_pow (w _)]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    (S.neutral i).even_sum_get_dim.neg_one_pow, one_mul]

open Vol

variable {Leg : Type} [Fintype Leg]

private lemma series_clock (c : ClockData Leg) {D : Type*} [CommRing D] [Algebra ℝ D]
    (x : c.Panel → D) (s : c.Panel → PowerSeries D)
    (hx : ∀ i, x i ^ (c.dim i + 1) = 0)
    (hs : ∀ i, s i * (1 + PowerSeries.C (x i) * PowerSeries.X) ^ (c.dim i + 1) = 1)
    (h w : c.Panel → ℝ) (j : ℝ) :
    seriesCap c.totalDim c.totalDim (∑ i, h i • x i) (widthSeries c.dim w s) j =
      c.contact w h j • ∏ i, x i ^ c.dim i := by
  classical
  rw [show c.totalDim = ∑ i, c.dim i from rfl, seriesCap_eq_expansion]
  exact c.contact_top hx (s := fun i a => PowerSeries.coeff a (s i))
    (fun i => by
      rw [show PowerSeries.mk _ = s i by ext; simp]
      exact hs i) h w j

lemma Batan.seriesCap {S : Shape R} (B : S.Batan) (c : ClockData Leg)
    (e : c.Panel ≃ S.Panel)
    (hd : ∀ i, c.dim i = (S.profile (e i).1).panelDim (e i).2)
    (h w : S.Panel → ℝ) (j : ℝ) :
    RA.area S.arenaOrient
      (seriesCap (∑ i : S.Panel, (S.profile i.1).panelDim i.2) S.dim
        (∑ i, h i • B.X i)
        (widthSeries (fun i => (S.profile i.1).panelDim i.2) w
          (fun i => (segreDual (B.E i)).map RA.of.toRingHom)) j) =
      c.contact (w ∘ e) (h ∘ e) j := by
  let d (i : S.Panel) := (S.profile i.1).panelDim i.2
  let s (i : S.Panel) := (segreDual (B.E i)).map RA.of.toRingHom
  have f : ∑ i, d i = S.dim := by rw [Fintype.sum_sigma]; rfl
  have g : c.totalDim = S.dim := by rw [ClockData.totalDim,← f]; exact Fintype.sum_equiv e _ _ hd
  have t : widthSeries d w s = widthSeries c.dim (w ∘ e) (s ∘ e) := by
    unfold widthSeries
    symm
    exact Fintype.prod_equiv e _ _ (fun i => by rw [hd]; rfl)
  have z := series_clock c (B.X ∘ e) (s ∘ e)
    (fun i => by rw [hd]; exact B.nil _)
    (fun i => by rw [hd]; exact B.segre _)
    (h ∘ e) (w ∘ e) j
  simp only [Function.comp_apply] at z
  rw [e.sum_comp (fun i => h i • B.X i)] at z
  rw [f,← g,t,z, map_smul]
  rw [Fintype.prod_equiv e _ (fun i => B.X i ^ d i) (fun i => by rw [hd]),
    B.top, smul_eq_mul, mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
