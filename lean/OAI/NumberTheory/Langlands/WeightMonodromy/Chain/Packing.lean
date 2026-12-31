module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Share
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Mass

/-!
# Packing the chain templates

Paper 7 K0. A grid slightly coarser than closed-home widths makes
both families (homes, drives) disjoint. Measure coverage via complement
length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square Set

variable {X : ℝ}

namespace Template

variable {t : Template X}

private lemma close {a b : Angle} (ha : |a.2 - t.θ| ≤ drift X / 16)
    (hb : |b.2 - t.θ| ≤ drift X / 16) : |a.2 - b.2| ≤ drift X / 8 := by
  refine (abs_sub_le a.2 t.θ b.2).trans ?_
  rw [abs_sub_comm _ b.2]
  exact (add_le_add ha hb).trans_eq (by ring)

/-- Margin from the endpoints suffices for all good-template properties. -/
lemma good_of_inside (h : Large X) (ht : |t.θ| ≤ 1 - drift X) : t.Good := by
  have hm₀ : t.home ⊆ arcOpen := fun _ a => near_inside h ht (home_near h a)
  have hd₀ : t.drive ⊆ arcOpen := fun _ a => near_inside h ht (drive_near h a)
  have hs₀ {m j} (hm : (↑(m : ℕ) : ℝ) ≤ X) (hj : j ≤ m) : t.strip m j ⊆ arcOpen :=
    fun _ a => near_inside h ht (strip_near h hm hj a)
  have hm₁ := hm₀.trans arcOpen_subset_arc
  refine {
    large := h
    inside := ht
    home := hm₀
    drive := hd₀
    strip := hs₀
    coord_home := coord_home' h
    coord_drive := coord_drive' h
    coord_anchor := coord_anchor' h
    mass_pos := mass_zone_pos hm₁ h.rad_pos
    mass_drive := mass_zone_compare h.rad_pos.le hm₁ (hd₀.trans arcOpen_subset_arc)
      (fun _ ha _ hb => close (home_near h ha) (drive_near h hb))
    mass_anchor := ?_
    lt_drive := fun _ hj _ _ hb hc => sub_pos.mp (sep_drive h hj hc hb).1
    lt_step := fun hm hj _ _ ha hc => sub_pos.mp (sep_step h hm hj ha hc).1
    shares := shares' h
  }
  intro m hm
  have hm₂ : t.anchor m ⊆ arc := (hs₀ hm (Nat.zero_le _)).trans arcOpen_subset_arc
  rw [anchor_eq] at hm₂ ⊢
  refine mass_zone_compare h.rad_pos.le hm₁ hm₂ ?_
  rw [← anchor_eq]
  exact fun _ ha _ hb => close (home_near h ha) (strip_near h hm (Nat.zero_le _) hb)

end Template

open Template

private lemma grid_fit (h : Large X) :
    ∃ (n : ℕ) (w : ℝ),
      rad X < w ∧ n * w ≤ 1 - drift X ∧ 1 - 3 * drift X ≤ n * rad X := by
  have hr := h.rad_pos
  have hd := h.drift_pos
  have hd' : 2 * drift X ≤ 1 := h.mul_ip_one (by norm_num) (show 0 < 500 by decide)
  let c := (1 - 2 * drift X) / rad X
  have hc : 0 ≤ c := div_nonneg (by linarith) hr.le
  refine ⟨⌊c⌋₊, rad X * (1 + drift X), ?_, ?_, ?_⟩
  · exact lt_mul_of_one_lt_right hr (by linarith)
  · rw [← mul_assoc]
    have h1 := (le_div_iff₀ hr).mp (Nat.floor_le hc)
    refine (mul_le_mul_of_nonneg_right h1 (add_nonneg zero_le_one hd.le)).trans ?_
    linarith only [sq_nonneg (drift X)]
  · have h1 := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one c)
    have : rad X ≤ drift X := h.ip_le (show 500 ≤ 3200 by decide)
    linarith only [h1, this]

private lemma grid_bound (h : Large X) {n : ℕ} {w : ℝ} (hw : rad X < w)
    (hu : n * w ≤ 1 - drift X) : 4 * n ≤ X ^ 5000 := by
  have hn : (n : ℝ) ≤ X ^ 3200 := by
    rw [← inv_inv (X ^ 3200), ← inv_pow X 3200]
    change _ ≤ (rad X)⁻¹
    rw [← one_div, le_div_iff₀ h.rad_pos]
    refine (mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg _)).trans ?_
    exact hu.trans (sub_le_self _ h.drift_pos.le)
  calc
    (4 : ℝ) * n ≤ X * X^3200 := mul_le_mul ((by norm_num : (4:ℝ) ≤ 1000).trans h.lower)
      hn (Nat.cast_nonneg _) h.pos.le
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ h.one (by decide)

private lemma grid_mass (h : Large X) {n : ℕ} (hl : 1 - 3 * drift X ≤ n * rad X)
    {f : Fin (4*n) → Set Angle}
    (hf : Pairwise fun i j => Disjoint (f i) (f j)) (hm : ∀ i, MeasurableSet (f i))
    (hz : ∀ i, sideMeasure.real (f i) = 2*rad X) :
    (∑ i, ω.real (f i)) ∈ Icc (1 - X⁻¹ ^ 100) 1 := by
  obtain ⟨lb,ub⟩ := sum_mass_lower hf hm hz
  refine ⟨le_trans ?_ lb, ub⟩
  apply sub_le_sub_left
  rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  apply le_trans _ (show 192 * drift X ≤ X⁻¹ ^ 100 from
    h.mul_ip_le (by norm_num) (show 100 < 500 by decide))
  linarith only [hl]

private def grid (X w : ℝ) {n : ℕ} (i : Face × Fin n) : Template X where
  face := i.1
  θ := (2 * i.2.val - (n:ℝ)) * w

private lemma grid_good (h : Large X) {n : ℕ} {w : ℝ} (hw : rad X < w)
    (hu : n * w ≤ 1 - drift X) (i : Face × Fin n) : (grid X w i).Good := by
  apply good_of_inside h
  dsimp only [grid]
  rw [abs_mul, abs_of_pos (h.rad_pos.trans hw)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (h.rad_pos.trans hw).le) hu
  have : (i.2.val : ℝ) < n := by exact_mod_cast i.2.isLt
  rw [abs_le]
  constructor <;> linarith only [this, Nat.cast_nonneg (α := ℝ) i.2.val]

private lemma grid_sep (h : Large X) {n : ℕ} {w : ℝ} (hw : rad X < w)
    {i j : Face × Fin n} (hij : i.2.val < j.2.val) :
    2 * rad X < (grid X w j).θ - (grid X w i).θ := by
  dsimp only [grid]
  have hv : (i.2.val : ℝ) + 1 ≤ j.2.val := by exact_mod_cast hij
  linarith only [hw, mul_le_mul_of_nonneg_right hv (h.rad_pos.trans hw).le]

private lemma grid_disjoint (h : Large X) {n : ℕ} {w : ℝ} (hw : rad X < w)
    {i j : Face × Fin n} (hij : i ≠ j) (c : ℝ) :
    Disjoint ((grid X w i).zone ((grid X w i).θ-c) (rad X))
      ((grid X w j).zone ((grid X w j).θ-c) (rad X)) := by
  rw [disjoint_left]
  intro a hi hj
  rw [mem_zone] at hi hj
  apply hij
  refine Prod.ext (hi.1.symm.trans hj.1) (Fin.ext ?_)
  obtain ⟨_,_⟩ := abs_le.mp hi.2
  obtain ⟨_,_⟩ := abs_le.mp hj.2
  rcases lt_trichotomy i.2.val j.2.val with hlt | he | hgt
  · linarith [grid_sep h hw hlt]
  · exact he
  · linarith [grid_sep h hw hgt]

theorem packingAPI : PackingAPI where
  pack {X} hX := by
    have h : Large X := hX
    obtain ⟨n,w,hw,hu,hl⟩ := grid_fit h
    let get (i : Fin (4*n)) := grid X w (finProdFinEquiv.symm i)
    have good (i) : (get i).Good := grid_good h hw hu _
    have home : Pairwise fun i j => Disjoint (get i).home (get j).home := by
      intro i j hij
      simpa only [sub_zero, Template.home, get] using grid_disjoint h hw (finProdFinEquiv.symm.injective.ne hij) 0
    have drive : Pairwise fun i j => Disjoint (get i).drive (get j).drive :=
      fun _ _ hij => grid_disjoint h hw (finProdFinEquiv.symm.injective.ne hij) _
    exact ⟨{
      n := 4*n
      get := get
      good := good
      bound := by rw [Nat.cast_mul, Nat.cast_ofNat]; exact grid_bound h hw hu
      home := home
      drive := drive
      mass_home := grid_mass h hl home (fun i => (get i).measurable_home)
        (fun i => sideMeasure_zone ((good i).home.trans arcOpen_subset_arc) h.rad_pos.le)
      mass_drive := grid_mass h hl drive (fun i => (get i).measurable_drive)
        (fun i => sideMeasure_zone ((good i).drive.trans arcOpen_subset_arc) h.rad_pos.le)
    }⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
