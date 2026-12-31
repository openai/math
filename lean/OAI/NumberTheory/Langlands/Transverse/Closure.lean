module

public import OAI.NumberTheory.Langlands.Transverse.Proof
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Building the universal approximate transverse projection

Use the scatter on X ⊕ Y. Project to the first k rows of mass close to Y,
then through inverse scatter to Y. The second leg uses the estimate on the
complementary rows. This avoids needing stable splitting before the universal
transverse theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ}
variable {P : PP C} {T : TensorPP P.toRawPP} {L : P.Length}
variable {X Y Z W : C} {ε : ℝ}

theorem bal_split (h : Eval r T L) {D : P.pred X} {y η : ℝ}
    (hb : Balanced r T L D y η) {i : Mor X Z} {p : Mor Z X} (hi : i ≫ₐ p = aid _) :
    Balanced r T L (P.map i D) y η := by
  intro B U
  have hf := P.pre_mono (B ◁ₐ i) (P.map_le_iff.mp (T.cyl_nat p U))
  rw [← P.pre_seq, ← wl_seq, hi, tMap_aid, P.pre_aid] at hf
  apply le_trans _ (hb B U)
  rw [TensorPP.rect, T.lcyl_map, inf_comm, ← P.map_inf_pre]
  apply (h.map_le _ _).trans
  exact h.mono (le_inf (inf_le_right.trans hf) inf_le_left)

open bip

omit [Tensor C] in
theorem ker_snd (X Y : C) :
    P.pre (snd : Mor (bip X Y) Y) ⊥ ≤ P.map inl ⊤ := by
  rw [← P.pre_aid (P.map inl ⊤), ← total]
  refine le_trans (le_inf ?_ ?_) (P.le_pre_add _ _ _)
  · rw [P.pre_seq, ← P.map_le_iff]
    exact le_top.trans (P.le_pre_map _ _)
  · rw [P.pre_seq]
    exact P.pre_mono _ bot_le

theorem Projects.via_bip {Z' : C}
    (e : Mor (bip X Y ⊗ₒ W) (bip X Y ⊗ₒ W))
    {a : Mor (bip X Y ⊗ₒ W) Z} {b : Mor (bip X Y ⊗ₒ W) Z'}
    (ha : e ≫ₐ a = a) (hb : e ≫ₐ b = 0)
    (pa : Projects r a (r Y) (ε / 2)) (pb : Projects r b (r X) (ε / 2)) :
    Projects r (inl ▷ₐ W ≫ₐ e ≫ₐ snd ▷ₐ W) (r Y) ε := by
  intro Q T L h D η hD
  let K := T.cyl W D ⊓ Q.pre (inl ▷ₐ W ≫ₐ e ≫ₐ snd ▷ₐ W) ⊥
  let K₁ : Q.pred (bip X Y ⊗ₒ W) := Q.map (inl ▷ₐ W) K
  have hm : L K ≤ L K₁ := by
    have : L (Q.map (fst ▷ₐ W) K₁) ≤ L K₁ := h.map_le _ _
    simpa only [K₁, ← Q.map_seq, ← wr_seq, inl_fst, tMap_aid, Q.map_aid] using this
  have h₁ : K₁ ⊓ Q.pre e ⊥ ≤ T.cyl W (Q.map inl D) ⊓ Q.pre a ⊥ := by
    apply inf_le_inf
    · rw [T.cyl_map]
      exact Q.map_mono _ inf_le_left
    · rw [← ha, Q.pre_seq]
      exact Q.pre_mono _ bot_le
  have h₂ : Q.map e K₁ ≤ T.cyl W (Q.map inl ⊤) ⊓ Q.pre b ⊥ := by
    apply le_inf
    · apply le_trans _ (T.cyl_mono W (ker_snd X Y))
      rw [T.cyl_pre, T.cyl_bot, Q.map_le_iff]
      unfold K₁
      rw [Q.map_le_iff, ← Q.pre_seq, ← Q.pre_seq, Mor.seq_assoc]
      exact inf_le_right
    · rw [Q.map_le_iff, ← Q.pre_seq, hb, Q.pre_zero]
      exact le_top
  apply hm.trans
  rw [L.add e K₁]
  apply (add_le_add (h.mono h₁) (h.mono h₂)).trans
  have ha' := pa h (bal_split h hD (inl_fst X Y))
  have hb' := pb h (bal_split h (Balanced.ambient h ⊤) (inl_fst X Y))
  apply (add_le_add ha' hb').trans
  linear_combination

theorem mask [QLinear C] (Z N : C) {n : ℕ} (s : Finset (Fin n)) :
    ∃ e, e ≫ₐ readout Z N (fun i : s => i.val) = readout Z N (fun i : s => i.val) ∧
      e ≫ₐ readout Z N (fun i : ↥(sᶜ) => i.val) = 0 := by
  let σ := scatter Z N n
  let proj (i : Fin n) := σ.hom ≫ₐ bipro.proj _ i
  let e := bipro.lift (fun i => if i ∈ s then proj i else 0) ≫ₐ σ.inv
  have he (i) : e ≫ₐ proj i = if i ∈ s then proj i else 0 := by
    unfold proj e
    rw [Mor.seq_assoc, σ.inv_hom_seq, bipro.lift_proj]
  refine ⟨e, bipro.ext_in (fun i => ?_), bipro.ext_in (fun i => ?_)⟩
  · rw [Mor.seq_assoc, readout_proj]
    exact (he i).trans (ite_eq_left i.property)
  · rw [Mor.seq_assoc, readout_proj, Mor.zero_seq]
    exact (he i).trans (ite_eq_right (Finset.mem_compl.mp i.property))

open Filter Topology

theorem width (m : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ m * (1 / n + 1 / (4 * √n)) ≤ ε := by
  have ht : Tendsto (fun n : ℕ => m * (1 / n + 1 / (4 * √n))) atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => (4 : ℝ) * √n) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    simpa only [add_zero, mul_zero] using
      ((tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ)).add
        (hs.const_div_atTop 1)).const_mul m
  exact ((eventually_gt_atTop 0).and (ht.eventually (ge_mem_nhds hε))).exists

theorem rows {θ : ℝ} (hp : 0 ≤ θ) (hq : θ ≤ 1) {n : ℕ} (hn : 0 < n) :
    ∃ s : Finset (Fin n), θ - (s.card : ℝ) / n ≤ 1 / n ∧
      1 - θ - (sᶜ.card : ℝ) / n ≤ 1 / n := by
  let k := ⌊θ * n⌋₊
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : k ≤ θ * (n : ℝ) := Nat.floor_le (mul_nonneg hp hn'.le)
  have hk' : θ * (n : ℝ) ≤ k + 1 := (Nat.lt_floor_add_one _).le
  have hk'' : k ≤ (n : ℝ) := by
    linear_combination hk + (n : ℝ) * hq
  have hl : k ≤ n := by exact_mod_cast hk''
  let s := Finset.univ.map (Fin.castLEEmb hl)

  have hs : s.card = k := by simp [s]
  refine ⟨s, ?_⟩
  rw [Finset.card_compl, hs, Fintype.card_fin, Nat.cast_sub hl]
  constructor
  · field_simp
    linear_combination hk'
  · field_simp
    linarith

theorem small_projection [QLinear C] (hw : Weighting r) (Z N : C)
    {θ : ℝ} (hp : 0 ≤ θ) (hq : θ ≤ 1) {n : ℕ} (hn : 0 < n)
    (hwid : r Z * (1 / n + 1 / (4 * √n)) ≤ ε)
    {s : Finset (Fin n)} (hs : θ - (s.card : ℝ) / n ≤ 1 / n) :
    Projects r (readout Z N (fun i : s => i.val)) (θ * r Z) ε := by
  intro Q T L h D η hb
  let := finiteAPI
  apply (FiniteAPI.projection hw Z N hn Subtype.val_injective hp hq h hb).trans
  apply mul_le_mul_of_nonneg_right _ (hw.nonneg _)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ h.scale_nonneg
  rw [Fintype.card_coe]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (max_le hs (by positivity)) (noise_le n θ)) (hw.nonneg _)).trans hwid

public theorem approxAPI : ApproxAPI where
  approx := by
    intro C _ _ r hw hall X Y w ε hw0 hε
    rcases (hw.nonneg X).eq_or_lt with hx | hx
    · obtain ⟨W, hW⟩ := hall w hw0.le
      refine ⟨W, 0, hW, ?_⟩
      intro Q T L h D η hb
      apply (h.upper _).trans
      rw [hw.mul, ← hx, zero_mul, mul_zero]
      exact mul_nonneg (add_nonneg (hb.nonneg h hw) (mul_nonneg h.scale_nonneg hε.le))
        (hw.nonneg _)
    let Z := bip X Y
    have hr : r Z = r X + r Y := hw.bip X Y
    have hz : 0 < r Z := hr.symm ▸ add_pos_of_pos_of_nonneg hx (hw.nonneg Y)
    let θ := r Y / r Z
    have hp : 0 ≤ θ := div_nonneg (hw.nonneg Y) hz.le
    have hq : θ ≤ 1 := (div_le_one hz).mpr (by rw [hr]; exact le_add_of_nonneg_left hx.le)
    have hy : θ * r Z = r Y := div_mul_cancel₀ _ hz.ne'
    have hx' : (1 - θ) * r Z = r X := by rw [sub_mul, one_mul, hy, hr, add_sub_cancel_right]

    obtain ⟨n, hn, hwid⟩ := width (r Z) (half_pos hε)
    obtain ⟨s, hs, hc⟩ := rows hp hq hn
    have hn' : 0 < n * r Z ^ (n-1) := by positivity
    obtain ⟨N, hN⟩ := hall _ (div_nonneg hw0.le hn'.le)
    have hW : r (battery Z N n) = w := by
      rw [hw.battery_mass, hN, mul_div_cancel₀ _ hn'.ne']

    obtain ⟨e, ha, hb⟩ := mask Z N s
    have pa := small_projection hw Z N hp hq hn hwid hs
    have pb := small_projection hw Z N (sub_nonneg.mpr hq) (sub_le_self _ hp) hn hwid hc
    rw [hy] at pa
    rw [hx'] at pb
    exact ⟨_, _, hW, Projects.via_bip e ha hb pa pb⟩

end OAI.NumberTheory.Langlands.Transverse
