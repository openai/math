module

public import OAI.Yamabe.Fredholm.LinearSign
public import OAI.Yamabe.Manifolds.Gram.OrientationGram
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.Yamabe.Manifolds.Alternating.TopFrame
import OAI.Yamabe.Manifolds.Alternating.BlockTriangular
import OAI.Yamabe.Fredholm.FrameSign
import OAI.Yamabe.Manifolds.Gram.Gram
import OAI.Yamabe.Manifolds.Gram.Basic

namespace OAI

/-!
# Volume forms and Gram determinants
-/

public section

set_option maxSynthPendingDepth 8

open Function Filter Set Topology
open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe

open Manifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ}
  {o o' : LinearOrientation E} {p : LinearOrientation F}
  {a : Alternating E ℝ n} {e : (Fin n → ℝ) →L[ℝ] E} {A : E →L[ℝ] F}

namespace Fredholm.LinearOrientation

theorem positiveForm_iff (he : Bijective e) :
    o.PositiveForm a ↔ 0 < o.sgn e * a (Density.col e) := by
  refine ⟨fun h => h e he, ?_⟩
  intro h e' he'
  obtain ⟨A, hA, rfl⟩ := Density.factor_det e he he'
  rw [Alternating.eval_col_comp, smul_eq_mul, ← mul_assoc, sgn_comp_mul_det, mul_assoc]
  exact mul_pos (abs_pos.mpr hA) h

theorem PositiveForm.pull {b : Alternating F ℝ n} (hb : p.PositiveForm b) (h : Pos o p A) :
    o.PositiveForm (Alternating.pull A b) := by
  intro e he
  rw [← h.sgn_comp]
  exact hb (A ∘L e) (h.1.comp he)

theorem PositiveForm.smul (ha : o.PositiveForm a) {r : ℝ} (hr : 0 < r) :
    o.PositiveForm (r • a) := by
  intro e he
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_pos hr (ha _ he)

theorem PositiveForm.smul_units (ha : o.PositiveForm a) (s : ℤˣ) :
    (s • o).PositiveForm (((s : ℤ) : ℝ) • a) := by
  intro e he
  rw [sgn_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using ha e he

variable [FiniteDimensional ℝ E]

theorem PositiveForm.ne_zero (ha : o.PositiveForm a) (hn : Module.finrank ℝ E = n) : a ≠ 0 := by
  rintro rfl
  simpa using ha _ (Density.someFrame_bijective hn)

theorem PositiveForm.unique (ha : o.PositiveForm a) (ha' : o'.PositiveForm a)
    (hn : Module.finrank ℝ E = n) : o = o' := by
  have he := Density.someFrame_bijective hn
  have h := ha _ he
  have h' := ha' _ he
  rw [← sgn_injective he]
  rcases sgn_eq_or o he with e1 | e1 <;>
    rcases sgn_eq_or o' he with e2 | e2 <;>
    rw [e1, e2]
  all_goals first | rfl | (rw [e1] at h; rw [e2] at h'; linarith)

omit [FiniteDimensional ℝ E] in
private theorem signing (he : Bijective e) (x : ℝ) :
    ∃ o : LinearOrientation E, o.sgn e * |x| = x := by
  let o := cmap e (standard n)
  have h : o.sgn e = 1 := sgn_eq_one_iff.mpr (pos_cmap _ he)
  rcases le_total 0 x with h0 | h0
  · exact ⟨o, by rw [h, one_mul, abs_of_nonneg h0]⟩
  · exact ⟨(-1 : ℤˣ) • o, by simp [sgn_smul, h, abs_of_nonpos h0]⟩

theorem exists_positiveForm (hn : Module.finrank ℝ E = n) (ha : a ≠ 0) :
    ∃ o : LinearOrientation E, o.PositiveForm a := by
  let e := Density.someFrame E n
  have he : Bijective e := Density.someFrame_bijective hn
  have hv : a (Density.col e) ≠ 0 := fun hv => ha (Alternating.ext_col he hv)
  obtain ⟨o, ho⟩ := signing he (a (Density.col e))
  refine ⟨o, (positiveForm_iff he).mpr ?_⟩
  rw [← ho, ← mul_assoc, sgn_mul_self o he, one_mul]
  exact abs_pos.mpr hv

omit [FiniteDimensional ℝ E] in
theorem PositiveForm.eventually (ha : o.PositiveForm a) :
    ∀ᶠ b in 𝓝 a, o.PositiveForm b := by
  by_cases h : ∃ e : (Fin n → ℝ) →L[ℝ] E, Bijective e
  · obtain ⟨e, he⟩ := h
    have hc : Continuous (fun b : Alternating E ℝ n => o.sgn e * b (Density.col e)) := by
      simp_rw [← Alternating.evalCol_apply he]
      exact continuous_const.mul (Alternating.evalCol he).continuous
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (ha e he))] with b hb
    exact (positiveForm_iff he).mpr hb
  · exact Eventually.of_forall fun _ e he => (h ⟨e, he⟩).elim

theorem pos_of_positiveForm_pull {b : Alternating F ℝ n}
    (hn : Module.finrank ℝ E = n) (hb : p.PositiveForm b)
    (ha : o.PositiveForm (Alternating.pull A b)) (hA : Bijective A) :
    Pos o p A := by
  have h := pos_cmap_symm p hA
  rw [ha.unique (hb.pull h) hn]
  exact h

end Fredholm.LinearOrientation

namespace Manifolds.Gram

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem volForm_col (g : Gram E) (o : LinearOrientation E)
    (hn : Module.finrank ℝ E = n) (e : (Fin n → ℝ) →L[ℝ] E) :
    volForm g o n (Density.col e) = o.sgn e * g.density e := by
  let b := Density.someFrame E n
  have hb : Bijective b := Density.someFrame_bijective hn
  -- Pick the unique multiple at b, then use determinant equivariance.
  let a : Alternating E ℝ n := (Alternating.evalCol hb).symm (o.sgn b * g.density b)
  have h : a (Density.col b) = o.sgn b * g.density b := by
    rw [← Alternating.evalCol_apply hb]; exact (Alternating.evalCol hb).apply_symm_apply _
  rw [volForm]
  refine Classical.epsilon_spec (p := fun μ : Alternating E ℝ n =>
    ∀ e, μ (Density.col e) = o.sgn e * g.density e) ⟨a, ?_⟩ e
  intro e
  obtain ⟨A, rfl⟩ := Density.factor b hb e
  rw [Alternating.eval_col_comp, h, smul_eq_mul, density_comp,
    ← mul_assoc (o.sgn _), LinearOrientation.sgn_comp_mul_abs_det, mul_assoc]

theorem abs_volForm_col (g : Gram E) (o : LinearOrientation E)
    (hn : Module.finrank ℝ E = n) (e : (Fin n → ℝ) →L[ℝ] E) :
    |volForm g o n (Density.col e)| = g.density e := by
  obtain ⟨A, rfl⟩ := Density.factor _ (Density.someFrame_bijective hn) e
  rw [Alternating.eval_col_comp, volForm_col _ _ hn, smul_eq_mul,
    abs_mul, abs_mul, LinearOrientation.abs_sgn _ (Density.someFrame_bijective hn),
    abs_of_nonneg (density_nonneg ..), one_mul, density_comp]

theorem sgn_mul_volForm_col (g : Gram E) (o : LinearOrientation E)
    (hn : Module.finrank ℝ E = n) (e : (Fin n → ℝ) →L[ℝ] E) :
    o.sgn e * volForm g o n (Density.col e) = g.density e := by
  obtain ⟨A, rfl⟩ := Density.factor _ (Density.someFrame_bijective hn) e
  rw [Alternating.eval_col_comp, volForm_col _ _ hn, smul_eq_mul, ← mul_assoc,
    LinearOrientation.sgn_comp_mul_det, mul_assoc, ← mul_assoc (o.sgn _),
    LinearOrientation.sgn_mul_self _ (Density.someFrame_bijective hn), one_mul, density_comp]

theorem volForm_smul (g : Gram E) (o : LinearOrientation E)
    (hn : Module.finrank ℝ E = n) (s : ℤˣ) :
    volForm g (s • o) n = ((s : ℤ) : ℝ) • volForm g o n := by
  apply Alternating.ext_col (Density.someFrame_bijective hn)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, volForm_col _ _ hn,
    volForm_col _ _ hn, LinearOrientation.sgn_smul, mul_assoc]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem rank_of_pos (hn : Module.finrank ℝ E = n)
    (h : LinearOrientation.Pos o p A) : Module.finrank ℝ F = n :=
  (LinearEquiv.ofBijective A.toLinearMap h.1).symm.finrank_eq.trans hn

theorem volForm_pull (g : Gram F) (hn : Module.finrank ℝ E = n)
    (h : LinearOrientation.Pos o p A) :
    volForm (g.pull A) o n = Alternating.pull A (volForm g p n) := by
  apply Alternating.ext_col (Density.someFrame_bijective hn)
  change _ = volForm g p n (Density.col (A ∘L Density.someFrame E n))
  rw [volForm_col _ _ hn, volForm_col _ _ (rank_of_pos hn h), h.sgn_comp, density_pull]

theorem exists_volForm_eq (g : Gram E)
    (he : Bijective e) (ha : |a (Density.col e)| = g.density e) :
    ∃ o : LinearOrientation E, volForm g o n = a := by
  have hn : Module.finrank ℝ E = n :=
    (Density.frameEquiv e he).toLinearEquiv.symm.finrank_eq.trans (Module.finrank_fin_fun ..)
  obtain ⟨o, ho⟩ := LinearOrientation.signing he (a (Density.col e))
  refine ⟨o, Alternating.ext_col he ?_⟩
  rw [volForm_col _ _ hn, ← ha, ho]

theorem volForm_real : volForm (std ℝ) LinearOrientation.real 1 =
    Alternating.of1 (ContinuousLinearMap.id ℝ ℝ) := by
  apply Alternating.ext_col Density.realFrame_bijective
  rw [volForm_col _ _ (by simp), LinearOrientation.sgn_realFrame, one_mul, density_of_orthonormal]
  · change 1 = Density.col Density.realFrame 0
    exact (Density.col_realFrame _).symm
  · intro i j
    simp [Density.col_realFrame, Subsingleton.elim i j]

private theorem volForm_eq (g : Gram E) (o : LinearOrientation E) (hn : Module.finrank ℝ E = n)
    (he : Bijective e) :
    volForm g o n = (Alternating.evalCol he).symm (o.sgn e * g.density e) := by
  apply (Alternating.evalCol he).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, Alternating.evalCol_apply, volForm_col _ _ hn]

theorem continuous_volForm (o : LinearOrientation E) (hn : Module.finrank ℝ E = n) :
    Continuous (fun g : Gram E => volForm g o n) := by
  have he := Density.someFrame_bijective hn
  simp_rw [volForm_eq _ _ hn he]
  exact (Alternating.evalCol he).symm.continuous.comp (continuous_const.mul
    (continuous_density.comp (continuous_id.prodMk continuous_const)))

variable {g : Gram E} {h : Gram F}

theorem volForm_pos (o : LinearOrientation E) (hn : Module.finrank ℝ E = n) (hg : IsGram g) :
    o.PositiveForm (volForm g o n) := by
  intro e he
  rw [sgn_mul_volForm_col _ _ hn]
  exact hg.density_pos he.1

theorem volForm_ne_zero (o : LinearOrientation E) (hn : Module.finrank ℝ E = n) (hg : IsGram g) :
    volForm g o n ≠ 0 :=
  (volForm_pos o hn hg).ne_zero hn

theorem contDiffAt_volForm (o : LinearOrientation E) (hn : Module.finrank ℝ E = n)
    (hg : IsGram g) (k : ℕ∞) :
    ContDiffAt ℝ k (fun g : Gram E => volForm g o n) g := by
  have he := Density.someFrame_bijective hn
  simp_rw [volForm_eq _ _ hn he]
  exact (Alternating.evalCol he).symm.contDiff.contDiffAt.comp g (contDiffAt_const.mul
    ((contDiffAt_density g _ hg he.1).comp (f := fun g => (g, Density.someFrame E n))
      (g := fun p => density p.1 p.2) g (contDiffAt_id.prodMk contDiffAt_const)))

theorem volForm_of_iso (hn : Module.finrank ℝ E = n)
    (hi : IsGramIso g h A) (hp : LinearOrientation.Pos o p A) :
    volForm g o n = Alternating.pull A (volForm h p n) := by
  rw [← hi.pull_eq]
  exact volForm_pull h hn hp

theorem volForm_relativeDensity (g : Gram E) {h : Gram E} (o : LinearOrientation E)
    (hn : Module.finrank ℝ E = n) (hh : IsGram h) :
    volForm g o n = g.relativeDensity h • volForm h o n := by
  apply Alternating.ext_col (Density.someFrame_bijective hn)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, volForm_col _ _ hn,
    volForm_col _ _ hn, mul_left_comm (g.relativeDensity h), hh.rel_mul_density _ g hn]

theorem volForm_cross (o : LinearOrientation E) (p : LinearOrientation F)
    (hn : Module.finrank ℝ E = n) (hm : Module.finrank ℝ F = m)
    (hg : IsGram g) (_hh : IsGram h) :
    volForm (g.cross h) (LinearOrientation.prod o p) (n + m) =
      Alternating.scalarWedge (Alternating.pull (ContinuousLinearMap.fst ℝ E F) (volForm g o n))
        (Alternating.pull (ContinuousLinearMap.snd ℝ E F) (volForm h p m)) := by
  have dim : Module.finrank ℝ (E × F) = n + m := by rw [Module.finrank_prod, hn, hm]
  apply Alternating.ext_col (Density.append_bijective _ _
    (Density.someFrame_bijective hn) (Density.someFrame_bijective hm))
  rw [volForm_col _ _ dim, density_cross g h _ _ hg, LinearOrientation.sgn_append, Density.col_append,
    Alternating.scalarWedge_append, smul_eq_mul, volForm_col _ _ hn, volForm_col _ _ hm]
  exact mul_mul_mul_comm ..

-- Generalize beyond IsGram since smoothness will use nonsymmetric nearby forms.
omit [FiniteDimensional ℝ E] in
private theorem ratio_spec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : Bijective e) (hne : volForm g o n (Density.col e) ≠ 0) (α : Alternating E V n) :
    ∀ w, α w = volForm g o n w • ratio g o α := by
  rw [ratio]
  apply Classical.epsilon_spec (p := fun v => ∀ w, α w = volForm g o n w • v)
  refine ⟨(volForm g o n (Density.col e))⁻¹ • α (Density.col e), ?_⟩
  intro w
  obtain ⟨A, h⟩ := Density.factor e he (Density.ofCol w)
  rw [← Density.col_ofCol w, h, Alternating.eval_col_comp, Alternating.eval_col_comp, smul_eq_mul,
    mul_smul, smul_inv_smul₀ hne]

private theorem vol_some_ne (o : LinearOrientation E) (hn : Module.finrank ℝ E = n) (hg : IsGram g) :
    volForm g o n (Density.col (Density.someFrame E n)) ≠ 0 :=
  right_ne_zero_of_mul ((volForm_pos o hn hg) _ (Density.someFrame_bijective hn)).ne'

/-! ### Ratio -/

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem volForm_smul_ratio (o : LinearOrientation E)
    (hn : Module.finrank ℝ E = n) (hg : IsGram g)
    (α : Alternating E V n) (w : Fin n → E) :
    volForm g o n w • ratio g o α = α w :=
  (ratio_spec (Density.someFrame_bijective hn) (vol_some_ne o hn hg) α w).symm

theorem ratio_eq_of_eval {α : Alternating E V n} {w : Fin n → E} {v : V}
    (hn : Module.finrank ℝ E = n) (hg : IsGram g)
    (hw : volForm g o n w ≠ 0) (hv : volForm g o n w • v = α w) :
    ratio g o α = v :=
  smul_right_injective V hw ((volForm_smul_ratio _ hn hg α w).trans hv.symm)

private theorem ratio_eq (hn : Module.finrank ℝ E = n) (hg : IsGram g)
    {α : Alternating E V n} {v : V} (hv : ∀ w, volForm g o n w • v = α w) :
    ratio g o α = v :=
  ratio_eq_of_eval hn hg (vol_some_ne o hn hg) (hv _)

theorem density_smul_ratio (o : LinearOrientation E)
    (hn : Module.finrank ℝ E = n) (hg : IsGram g)
    (α : Alternating E V n) (e : (Fin n → ℝ) →L[ℝ] E) :
    g.density e • ratio g o α = o.sgn e • α (Density.col e) := by
  rw [← sgn_mul_volForm_col g o hn e, mul_smul, volForm_smul_ratio _ hn hg]

theorem ratio_volForm (o : LinearOrientation E)
    (hn : Module.finrank ℝ E = n) (hg : IsGram g) :
    ratio g o (volForm g o n) = 1 :=
  ratio_eq hn hg (fun _ => mul_one _)

theorem ratio_pull
    (hn : Module.finrank ℝ E = n) (hh : IsGram h)
    (hp : LinearOrientation.Pos o p A) (β : Alternating F V n) :
    ratio (h.pull A) o (Alternating.pull A β) = ratio h p β := by
  apply ratio_eq hn (hh.pull hp.1.1)
  intro w
  rw [volForm_pull _ hn hp]
  exact volForm_smul_ratio _ (rank_of_pos hn hp) hh β (A ∘ w)

theorem ratio_map (o : LinearOrientation E) (hn : Module.finrank ℝ E = n) (hg : IsGram g)
    (L : V →L[ℝ] W) (α : Alternating E V n) :
    ratio g o (Alternating.map L α) = L (ratio g o α) := by
  apply ratio_eq hn hg
  intro w
  rw [← map_smul, volForm_smul_ratio _ hn hg]
  rfl

theorem ratio_zero (o : LinearOrientation E) (hn : Module.finrank ℝ E = n) (hg : IsGram g) :
    ratio g o (0 : Alternating E V n) = 0 :=
  ratio_eq hn hg (fun _ => smul_zero _)

theorem ratio_add (o : LinearOrientation E) (hn : Module.finrank ℝ E = n) (hg : IsGram g)
    (α β : Alternating E V n) :
    ratio g o (α + β) = ratio g o α + ratio g o β := by
  apply ratio_eq hn hg
  intro w
  rw [smul_add, volForm_smul_ratio _ hn hg, volForm_smul_ratio _ hn hg]
  rfl

theorem ratio_smul (o : LinearOrientation E) (hn : Module.finrank ℝ E = n) (hg : IsGram g)
    (r : ℝ) (α : Alternating E V n) :
    ratio g o (r • α) = r • ratio g o α := by
  apply ratio_eq hn hg
  intro w
  rw [smul_comm, volForm_smul_ratio _ hn hg]
  rfl

theorem contDiffAt_ratio (o : LinearOrientation E) (hn : Module.finrank ℝ E = n)
    (hg : IsGram g) (α : Alternating E V n) (k : ℕ∞) :
    ContDiffAt ℝ k (fun p : Gram E × Alternating E V n => ratio p.1 o p.2) (g, α) := by
  let e := Density.someFrame E n
  have he : Bijective e := Density.someFrame_bijective hn
  let c (p : Gram E × Alternating E V n) := volForm p.1 o n (Density.col e)
  have hc : ContDiffAt ℝ k c (g, α) := by
    simp_rw [c, ← Alternating.evalCol_apply he]
    exact (Alternating.evalCol he).contDiff.contDiffAt.comp _
      ((contDiffAt_volForm o hn hg k).comp (f := Prod.fst)
        (g := fun g => volForm g o n) (g, α) contDiffAt_fst)
  have hne : c (g, α) ≠ 0 := vol_some_ne o hn hg
  have hd : ContDiffAt ℝ k (fun p : Gram E × Alternating E V n => p.2 (Density.col e)) (g, α) := by
    simp_rw [← Alternating.evalCol_apply he]
    exact (Alternating.evalCol he).contDiff.contDiffAt.comp _ contDiffAt_snd
  refine ((hc.inv hne).smul hd).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually_ne hne] with p hp
  change ratio p.1 o p.2 = (c p)⁻¹ • p.2 (Density.col e)
  rw [ratio_spec he hp p.2]
  exact (inv_smul_smul₀ hp _).symm

end Manifolds.Gram

end Yamabe

end
end OAI
