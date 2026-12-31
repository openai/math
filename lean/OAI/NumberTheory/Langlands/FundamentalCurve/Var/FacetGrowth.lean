module

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet.Beds
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet.Critical

/-!
# Growth theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet

open MatrixVolume.Process Filter
open scoped Ac

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
variable [Tensor N] [Abel N] [Measured N]
variable {L : Meter M P} {S : Scene P} (l : L.Sound S)
variable {A : Shape} {m : Machine P}

section

variable {s : ℝ}

lemma step_pos (hs : 0 < s) {n j} (hj : j < n) : 0 < M.stepLen s n j :=
  MatrixVolume.exitLength_pos ((M.pos_strip _).mpr (M.pd_eye.smul hs)) M.a hj

private lemma factor_scalar (hs : 0 ≤ s) :
    MatrixVolume.factor M.a (M.strip (s • M.eye Unit)) = s ^ M.a := by
  rw [M.factor_strip, M.det_scalar _ hs]
  simp

private lemma step_le (hs : 0 < s) {n j} (hj : j < n) :
    M.stepLen s n j ≤ (1 + s/n) ^ M.a := by
  let t (i : ℕ) : ℝ := 1 + i/n * (s-1)
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hj
  have ht (i) (hi : i ≤ n) : 0 < t i := by
    have h : (i:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hi)
    have h0 : (0:ℝ) ≤ i/n := by positivity
    unfold t
    rcases h0.eq_or_lt with he|he
    · rw [← he]; simp
    · linarith [mul_pos he hs]
  have he (i : ℕ) :
      MatrixVolume.interpolate (M.strip (s • M.eye Unit)) (i/n) =
        M.strip (t i • M.eye Unit) := by
    let : DecidableEq Unit := fun _ _ => Classical.propDecidable _
    rw [MatrixVolume.interpolate, M.strip_smul, M.strip_smul, M.eye_eq, M.strip_one]
    unfold t
    module
  rw [ModeAlg.stepLen, MatrixVolume.exitLength, he, he, factor_scalar (ht _ hj).le,
    factor_scalar (ht _ hj.le).le, ← Real.div_rpow (ht _ hj).le (ht _ hj.le).le]
  refine Real.rpow_le_rpow (div_nonneg (ht _ hj).le (ht _ hj.le).le)
    ((div_le_iff₀ (ht _ hj.le)).mpr ?_) M.a_pos.le
  rw [show t (j+1) = t j + (s-1)/n by unfold t; push_cast; ring,
    add_mul, one_mul, div_mul_eq_mul_div]
  gcongr
  rcases le_total s 1 with h|h
  · exact (sub_nonpos.mpr h).trans (mul_nonneg hs.le (ht _ hj.le).le)
  · refine le_trans (sub_le_self _ zero_le_one) (le_mul_of_one_le_right hs.le ?_)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h))

open Topology in
lemma step_bound (hs : 0 < s) :
    ∀ᶠ n in atTop, ∀ j < n, M.stepLen s n j ≤ 1 + 2 * M.a * s / n := by
  have hd : HasDerivAt (fun x : ℝ => (1+x) ^ M.a) M.a 0 := by
    simpa using HasDerivAt.rpow_const (HasDerivAt.const_add 1 (hasDerivAt_id' (0:ℝ)))
      (Or.inl (by norm_num) : (1:ℝ) + 0 ≠ 0 ∨ 1 ≤ M.a)
  have ht : Tendsto (fun n : ℕ => s/n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
        (eventually_gt_atTop 0).mono (fun n hn => by change s/n ≠ 0; positivity)⟩
  filter_upwards [((hasDerivAt_iff_tendsto_slope.mp hd).comp ht).eventually
    (ge_mem_nhds (show M.a < 2*M.a by linarith [M.a_pos]))] with n h j hj
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hj
  change slope _ 0 (s/n) ≤ 2*M.a at h
  rw [slope_def_field, add_zero, Real.one_rpow, sub_zero, div_le_iff₀ (by positivity),
    ← mul_div_assoc] at h
  rw [add_comm]
  exact (step_le hs hj).trans (sub_le_iff_le_add.mp h)

end

include l

lemma crop [TensorMeasured N] {n} (hn : 0 < n) {s : ℝ} (hs : 0 < s) {J : Type} [Fintype J]
    {c : Loom P A} {e : c.pos ≃ J × Fin n} (_hc : L.Individual c)
    (hi : ∀ i, L.InRange (c.lab i).stamp (M.steps e s i)) :
    len N (L.batch c (M.steps e s)).code = M.crop J s := by
  have hi' (i) :
      len N (L.check (c.lab i).stamp (M.steps e s i)).code = M.stepLen s n (e i).2 :=
    (l.window (hi i)).1.trans (sub_zero _)
  rw [len_batch, ← e.symm.prod_comp, Fintype.prod_prod_type]
  simp only [hi', Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ,
    ModeAlg.stepLen]
  rw [MatrixVolume.prod_exitLength ((M.pos_strip _).mpr (M.pd_eye.smul hs)) M.a hn,
    factor_scalar hs.le, ModeAlg.crop, Real.rpow_mul_natCast hs.le]

lemma bonuses_one {c : Loom P A} (hc : L.Individual c) : L.bonuses c = 1 :=
  Finset.prod_eq_one fun i _ => l.individual (hc.1 i)

variable [MatrixVolume.MixedTheorem]

lemma single (J : Type) [Fintype J] {s η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ {m : Machine P} {c : Loom P m.A} {e : c.pos ≃ J × Fin n},
      L.Green m → L.Individual c →
      L.sheetOver c (L.cov m) = M.bed e s →
      (∀ i, L.InRange (c.lab i).stamp (M.steps e s i)) →
      |S.total (m.take c) - S.total m * M.crop J s| ≤ η * S.total m ∧
      L.defect S m c (M.steps e s) ≤ η * S.total m := by
  filter_upwards [ready_tile l (fun _ : J => true) (M.pd_eye.smul hs) hη]
    with n h m c e hm hc hx hi
  rw [M.tile_scalar] at h
  let f : PaidSlots (Fintype.card J) true n ≃ c.pos :=
    (Equiv.prodCongr (order J) (Equiv.refl _)).trans e.symm
  have hw (i j) : M.steps e s (f (i,j)) = payment true (s • M.eye Unit) n j.val := by
    rw [ModeAlg.steps]
    change Sum.inr (0,M.stepLen s n (e (e.symm (_,j))).2) = _
    rw [e.apply_symm_apply]
    rfl
  have h' := run l h hm c (slow e) (fun _ => hc.1 _)
    (by rw [hx, bed_buds]) (.refl (m.take c)) (static_take (static_green l hm) hc.2)
    true (fun _ => rfl) f (fun _ j j' he => by obtain rfl : j = j' := Fin.ext he; rfl)
    (M.steps e s) hw hi
  simpa only [bonuses_one l hc, mul_one, M.det_scalar _ hs.le, ModeAlg.crop] using h'

private def nest (m : Machine P) (c d : Loom P m.A) :
    (m.take (c.pair d)).Iso ((m.take c).take d) where
  a := Equiv.refl _
  p := ⟨(Equiv.sumAssoc ..).symm, by rintro (_|(_|_)) <;> rfl⟩

lemma duplex (J : Shape) {r ε t η : ℝ} (hr : 0 < r) (hε : 0 < ε) (ht : 0 < t) (hη : 0 < η) :
    let s := t^2 * r * ε / (r+ε)
    s ≤ 1 →
    ∀ᶠ n in atTop,
      ∀ {m : Machine P} {c : Loom P m.A} {d : J.pos → Plug P m.A}
        {e : c.pos ≃ J.pos × Fin n},
      let p : Loom P m.A := ⟨J,d⟩
      L.Green m → L.Individual c → L.AllSpread p →
      L.sheetOver (c.pair p) (L.cov m) = M.duplex e r ε t →
      L.defect S (m.take c) p (fun _ => .inl (s • M.eye Unit)) ≤
        η * S.total m * L.bonuses p := by
  intro s hs
  have hri : Ripe M (s • M.eye Unit) := by
    refine ⟨M.pd_eye.smul (by unfold s; positivity), ?_⟩
    have h := M.psd_eye (ι := Unit) |>.smul (sub_nonneg.mpr hs)
    rw [sub_smul, one_smul] at h
    rw [← M.eye_eq]
    exact h
  let T := M.target ε t r J.pos
  let q := (order J.pos).toEmbedding.trans (sndA J J)
  have hp : M.PD T := M.pd_target hε ht.ne' hr
  have hpeel : M.peel T Sum.inr = M.tile _ (s • M.eye Unit) := by
    unfold T ModeAlg.target at *
    rw [hp.peel_inr, M.schur_target_left (by positivity), M.tile_scalar]
  have hi : (M.inv T).submatrix q q = M.tile _ (M.inv (s • M.eye Unit)) := by
    change ((M.inv T).submatrix Sum.inr Sum.inr).submatrix (order J.pos) (order J.pos) = _
    rw [← hp.inv_peel Sum.inr_injective, hpeel, hri.1.inv_tile _,
      M.tile_submatrix _ (order J.pos).injective]
  filter_upwards [ready l hp (flag _) q hri.1 hi hη] with n h m c d e p hm hc hd hx
  have hs' := static_take (static_take (static_green l hm) hc.2) (static_spread l hd)
  have htag (i) : L.tags (c.pair p) (doubleSlots e i) = !(flag _ i.1) := by
    obtain ⟨(i|i),j⟩ := i
    · exact hc.1 _
    · exact hd _
  have hrun := (run l h hm (c.pair p) (doubleSlots e)
    htag (by rw [hx]; exact duplex_buds ..) (nest m c p) hs'
    false (fun _ => rfl) (fastPaid _ n) (fun _ _ _ _ => rfl)
    (fun _ => .inl (s • M.eye Unit)) (fun _ _ => rfl)
    (fun i => ⟨hd i,hri⟩)).2
  rwa [L.bonuses_pair, bonuses_one l hc, one_mul] at hrun

variable [TensorMeasured N]

lemma jewel : L.Jewel S where
  positive := positive l
  fare := fare l
  fare_spread hc hp := fare_spread l hc hp
  rate_single := M.pollen_twin l.laws
  rate_lip := M.pollen_lipschitz l.laws
  gems := gems l
  prize := prize l
  critical := critical l

lemma growth : L.Growth S where
  step_pos := step_pos
  step_bound := step_bound
  crop hn _ hs _ _ _ _ _ hc hi := crop l hn hs hc hi
  single := single l
  duplex := duplex l

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

theorem growthTheorem [MatrixVolume.MixedTheorem] : GrowthTheorem where
  result h := ⟨Facet.jewel h, Facet.growth h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
