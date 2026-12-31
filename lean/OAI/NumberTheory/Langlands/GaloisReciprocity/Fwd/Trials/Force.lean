module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Trials.Encode
public import OAI.NumberTheory.Langlands.Score.NormalizedLaw
public import OAI.NumberTheory.Langlands.RankedMoments
public import OAI.NumberTheory.Langlands.Biscore.BiscorePair

/-!
# Forcing a linear combination

On a common grid realizing the signed family, pairings against both signs and a
norm certificate force the witness of `NormalCombo` to be the linear combination
read on this same grid. Thus we can conclude normal law there.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ProbabilityTheory
open scoped NNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

namespace Trials

open Samples
open Grid

variable {Ω L ι : Type} [Preorder Ω] [MeasurableSpace Ω]
  [CompleteLattice L] [Ranked L] [CutOK L]

variable {G : Grid Ω L} {X : ι → Bool → Score2 L} {x : Ω → ι → ℝ}

def Signs (G : Grid Ω L) (X : ι → Bool → Score2 L) (x : Ω → ι → ℝ) : Prop :=
  ∀ i b, G.Realizes (X i b) (fun w => sign b * x w i)

namespace Signs

omit [CutOK L] in
theorem pos (h : Signs G X x) (i : ι) : G.Realizes (X i false) (fun w => x w i) := by
  simpa [sign] using h i false

theorem neg (h : Signs G X x) (j i : ι) :
    (X j false).npair (X i true) = -(X j false).npair (X i false) := by
  unfold Score.npair
  rw [(h.pos j).pair (h i true), (h.pos j).pair (h.pos i)]
  simp [sign, integral_neg, neg_div]

private theorem term (h : Signs G X x) (i : ι) (a : ℝ) (W : Score L)
    (hn : (X i true).npair W = -(X i false).npair W) :
    ∃ Y : Score L, Y.L2 ∧ G.Realizes Y (fun w => a * x w i) ∧
      Y.npair W = a * (X i false).npair W := by
  rcases le_total 0 a with ha|ha
  · exact ⟨_, (X i false).l2.scale' _, (h.pos i).scale ha, Score.scale_npair _ _ ha⟩
  · have hh := neg_nonneg.mpr ha
    refine ⟨_, (X i true).l2.scale' (-a), ?_, ?_⟩
    · simpa [sign] using (h i true).scale hh
    · rw [Score.scale_npair _ _ hh, hn, neg_mul_neg]

theorem combo (h : Signs G X x) (hl : 0 < rk (⊤ : L)) (s : Finset ι) (a : ι → ℝ)
    (W : Score L) (hw : W.L2)
    (hn : ∀ i ∈ s, (X i true).npair W = -(X i false).npair W) :
    ∃ Y : Score L, Y.L2 ∧ G.Realizes Y (fun w => ∑ i ∈ s, a i * x w i) ∧
      ∑ i ∈ s, a i * (X i false).npair W ≤ Y.npair W := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, G.realizes_zero.l2_iff_memLp.mpr MemLp.zero,
      by simpa using G.realizes_zero, by simp [Score.npair]⟩
  | @insert i s hi ih =>
    obtain ⟨Y, hy, ry, le⟩ := ih (fun j hj => hn j (Finset.mem_insert_of_mem hj))
    obtain ⟨Z, hz, rz, e⟩ := h.term i (a i) W (hn i (Finset.mem_insert_self ..))
    simp only [Finset.sum_insert hi, ← e]
    refine ⟨_, hz.add' hy, rz.add ry, (add_le_add_right le _).trans ?_⟩
    unfold Score.npair
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Score.pair_add_le hz hy hw) hl.le

theorem npair (h : Signs G X x) {s : Finset ι} {a : ι → ℝ}
    {Y : Score L} (ry : G.Realizes Y (fun w => ∑ i ∈ s, a i * x w i))
    {Z : Score L} {z : Ω → ℝ} (hz : Z.L2) (rz : G.Realizes Z z) :
    Y.npair Z = ∑ i ∈ s, a i * (X i false).npair Z := by
  have hint (i) (_ : i ∈ s) : Integrable (fun w => a i * (x w i * z w)) G.law :=
    ((h.pos i).integrable_mul rz (X i false).l2 hz).const_mul _
  unfold Score.npair
  rw [ry.pair rz]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ hint, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_const_mul, (h.pos i).pair rz, mul_div_assoc]

theorem force (h : Signs G X x) (hl : 0 < rk (⊤ : L)) {s : Finset ι} {a : ι → ℝ}
    (hc : NormalCombo X s a) :
    (ENNReal.ofReal ((rk (⊤ : L))⁻¹) • G.law).map (fun w => ∑ i ∈ s, a i * x w i) =
      gaussianReal 0 (∑ i ∈ s, a i * ∑ j ∈ s, a j *
        (X j false).npair (X i false)).toNNReal := by
  obtain ⟨W, law, pair, norm⟩ := hc
  have hn (i) (hi : i ∈ s) : (X i true).npair W = -(X i false).npair W := by
    rw [Score.npair_comm, pair i hi, Score.npair_comm (X i false).toScore W, pair i hi]
    simp [h.neg, Finset.sum_neg_distrib]
  obtain ⟨Y,hy,ry,le⟩ := h.combo hl s a W W.l2 hn
  have hw : W.npair W ≤ Y.npair W := by
    rw [norm]
    simpa only [fun i => Score.npair_comm (X i false).toScore W] using le
  have he : Y.npair Y = W.npair W := by
    rw [h.npair ry hy ry, norm]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Score.npair_comm, pair i hi, h.npair ry (X i false).l2 (h.pos i)]
  have hd : Y.nd2 W = 0 := by
    nlinarith [Score.nd2_sq hy W.l2]
  have ey : Y = W := Score.eq_of_d2_eq_zero hy W.l2
    ((div_eq_zero_iff.mp hd).resolve_right (Real.sqrt_pos.mpr hl).ne')
  rw [Measure.map_smul _ ry.meas.aemeasurable, ← ry.law, ey, ← Score.nlaw, law, norm]
  rw [Finset.sum_congr (s₁ := s) rfl (fun i hi => congrArg (a i * ·) (pair i hi false))]

end Signs

theorem rank_pos {X : Strip L} (h : Standard X) : 0 < rk (⊤ : L) := by
  refine (rk_nonneg _).lt_of_ne ?_
  intro he
  have h2 := h.gram (0,false) (0,false) false false
  norm_num [Score.npair, ← he, sign] at h2

section Gaussian

variable {X Y : Strip L} {x y : Ω → Raw}
  {μ : Measure Ω} [IsFiniteMeasure μ]
  (hm : μ = ENNReal.ofReal ((rk (⊤ : L))⁻¹) • G.law)
include hm

theorem Signs.iid (hx : Signs G X x) (hX : Standard X) (mx : Measurable x) :
    MeasurePreserving x μ (Trials.iid Index 2) := by
  refine ⟨mx, law_normals mx fun s a => ?_⟩
  rw [hm, hx.force (rank_pos hX) (hX.normal s a)]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [hX.gram, sign, hi]
  ring

open scoped ComplexConjugate

theorem Signs.mixed {ρ : ℂ} (hx : Signs G X x) (hy : Signs G Y y)
    (hX : Standard X) (hY : Standard Y) (hc : Coupling ρ X Y) (hb : ‖ρ‖ ≤ 1)
    (mx : Measurable x) (my : Measurable y) :
    Mixed μ x y ρ where
  left := hx.iid hm hX mx
  right := hy.iid hm hY my
  sum p q := by
    let Z (i : Index) := if i.2 then Y (i.1,q) else X (i.1,p)
    let z (w : Ω) (i : Index) := if i.2 then y w (i.1,q) else x w (i.1,p)
    have hz : Signs G Z z := by
      rintro ⟨i,_|_⟩ b
      · exact hx _ b
      · exact hy _ b
    have mz : Measurable (fun w i => x w (i,p) + y w (i,q)) := by fun_prop
    refine ⟨mz, law_normals mz fun s a => ?_⟩
    let b (i : Index) := a i.1
    let t : Finset Index := s ×ˢ Finset.univ
    have e : (fun w => ∑ i ∈ s, a i * (x w (i,p) + y w (i,q))) =
        (fun w => ∑ i ∈ t, b i * z w i) := by
      simp [t, Finset.sum_product, z, b, mul_add, add_comm]
    have hn : NormalCombo Z t b := hc.normal p q s a
    rw [e, hm, hz.force (rank_pos hX) hn, Real.coe_toNNReal _ (mixVar_mem hb p q).1]
    congr 2
    simp only [t, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => ?_
    have swap (j k) := Score.npair_comm (Y j false).toScore (X k false)
    simp [Z, b, swap, hX.gram, hY.gram, hc.gram, sign, hi, Finset.sum_add_distrib,
      -Complex.mul_re]
    unfold mixVar cross
    ring

end Gaussian
/-! ## Commuting signed readings -/

section

variable {X Y : Strip L} {ρ : ℂ}

def gauge (h : Standard X) (i : Index) : Biscore L where
  pos := X i false
  neg := X i true
  opp := by
    have hz : (0 : Score L).L2 := Score.Bounded.l2 (by simp)
    refine Score.eq_of_d2_eq_zero ((X i false).l2.add' (X i true).l2) hz (sq_eq_zero_iff.mp ?_)
    rw [Score.d2_zero_sq, Score.add_pair_self (X i false).l2 (X i true).l2]
    refine (div_eq_zero_iff.mp ?_).resolve_right (rank_pos h).ne'
    rw [add_div, add_div, mul_div_assoc, ← Score.npair, ← Score.npair, ← Score.npair]
    norm_num [h.gram, sign]

theorem gauge_comm_of (hx : Standard X) (hy : Standard Y) (i j)
    (h : ∀ b, (X i false).npair (Y j b) + (X i true).npair (Y j b) = 0) :
    (gauge hx i).Comm (gauge hy j) := by
  have hr (b) : (gauge hx i).Respects (Y j b) := by
    refine (Biscore.respects_iff_pair (P := gauge hx i)
      (X i false).l2 (X i true).l2 (Y j b).l2).mpr ?_
    have h := h b
    rw [Score.npair, Score.npair, ← add_div] at h
    exact (div_eq_zero_iff.mp h).resolve_right (rank_pos hx).ne'
  exact ⟨hr false, hr true⟩

theorem gauge_comm (h : Standard X) (i j) : (gauge h i).Comm (gauge h j) :=
  gauge_comm_of _ _ _ _ fun b => by
    rw [h.gram, h.gram]
    split <;> simp [sign]

theorem gauge_cross (hx : Standard X) (hy : Standard Y) (hc : Coupling ρ X Y) (i j) :
    (gauge hx i).Comm (gauge hy j) :=
  gauge_comm_of _ _ _ _ fun b => by
    rw [hc.gram, hc.gram]
    split <;> simp [sign]

end

end Trials
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
