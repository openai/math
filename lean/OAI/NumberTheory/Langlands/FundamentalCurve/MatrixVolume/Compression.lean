module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Secant

/-!
# Uniform volume bounds on compressions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


variable [Fintype ι]

/-- Induct on PSD increments by decomposing into squares. -/
lemma psd_induction (P : Sq n ι → Prop) (zero : P 0)
    (add : ∀ F G, Herm A F → Herm A G → PSD F → PSD G →
      P F → P G → P (F+G))
    (square : ∀ x, Column A x → P (sqr x))
    (hD : Herm A D) (hp : PSD D) : P D := by
  classical
  obtain ⟨x,hx,rfl⟩ := sum_squares hD.over hp
  clear hD hp
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add _ _ (hx i).sqr (herm_sum _ _ fun j _ => (hx j).sqr) (psd_sqr _)
      (PSD.sum _ _ fun _ _ => psd_sqr _) (square _ (hx i)) ih

namespace Laws
variable (L : Laws A a V)
include L

lemma mono_R (hD : Herm A D) (hE : Herm A E) (hp : PSD (E-D))
    (hx : Column A x) :
    V.R a D x ≤ V.R a E x := by
  apply (L.R_isLUB hD hx).2
  rintro _ ⟨t,ht,rfl⟩
  exact (L.mono_loss hD hE hp hx ht).trans (L.loss_le_R hE hx _)

/-- Simple convexity estimate along PSD directions. -/
lemma cross {F : Sq n ι} (hF : Herm A F) (hp : PSD F) {t : ℝ} (ht : 0 < t)
    (hD : Herm A D) (hE : Herm A E) (hle : PSD (E-D)) :
    V.v D - V.v (D - t • F) ≤ t * (V.v (E+F) - V.v E) := by
  revert D E
  refine psd_induction (fun F => ∀ {D E}, Herm A D → Herm A E → PSD (E-D) →
    V.v D - V.v (D - t • F) ≤ t * (V.v (E+F) - V.v E)) ?_ ?_ ?_ hF hp
  · intros; simp
  · intro F G hF _ pF _ iF iG D E hD hE hle
    have hle' : PSD (E + F - (D - t • F)) := by
      rw [show E + F - (D - t • F) = E-D + F + t • F by abel]
      exact (hle.add pF).add (pF.smul ht.le)
    rw [smul_add, ← sub_sub, ← add_assoc]
    linarith [iF hD hE hle, iG (hD.sub (hF.smul t)) (hE.add hF) hle']
  · intro x hx D E hD hE hle
    apply (div_le_iff₀' ht).mp
    calc
      _ ≤ V.R a D x := L.R_backward hD hx ht
      _ ≤ V.R a E x := L.mono_R hD hE hle hx
      _ ≤ _ := by simpa using L.R_forward hE hx one_pos

end Laws

lemma psd_dom [DecidableEq ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Sq n ι, D.IsHermitian → PSD ((C * ‖D‖) • 1 - D) := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (pos_near (Pos.one (ι := ι) (n := n)))
  refine ⟨2/ε, by positivity, ?_⟩
  intro D hD
  by_cases hd : D = 0
  · simp [hd, PSD.zero]
  let r := 2/ε * ‖D‖
  have hr : 0 < r := by unfold r; positivity
  have hv : 1 - r⁻¹ • D ∈ Metric.ball (1 : Sq n ι) ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr]
    rw [show r * ε = 2 * ‖D‖ by unfold r; field_simp]
    linarith [norm_pos_iff.mpr hd]
  have hh := h hv (isHermitian_one.sub (hD.smul (IsSelfAdjoint.all _)))
  simpa [smul_sub, smul_smul, hr.ne'] using hh.psd.smul hr.le

lemma Laws.compression_bound [DecidableEq ι] (L : Laws A a V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Type} [Fintype κ] {X : Rect n κ ι} {D E : Sq n κ}
      {H : Sq n ι}, Over A X → Herm A D → Herm A E → Herm A H → D-E = X * H * Xᴴ →
      V.v D - V.v E ≤ C * envelope a (D + X * (1 : Sq n ι) * Xᴴ) * ‖H‖ := by
  obtain ⟨C,hC,h⟩ := psd_dom (ι := ι) (n := n)
  refine ⟨C,hC,?_⟩
  intro κ _ X D E H hX hD hE hH hde
  by_cases hh : H = 0
  · simp [hh] at hde; simp [hh, sub_eq_zero.mp hde]
  let t := C * ‖H‖
  have ht : 0 < t := by unfold t; positivity
  let F := X * (1 : Sq n ι) * Xᴴ
  have hf : Herm A F := Herm.one.sandwich hX
  have pf : PSD F := Pos.one.psd.sandwich X
  have he : PSD (E - (D - t • F)) := by
    rw [show E - (D - t • F) = t • F - (D-E) by abel, hde]
    simpa [Matrix.mul_sub, Matrix.sub_mul, F, t] using (h H hH.1).sandwich X
  calc
    _ ≤ V.v D - V.v (D - t • F) := by
      gcongr
      exact L.mono (hD.sub (hf.smul t)) hE he
    _ ≤ t * (V.v (D+F) - V.v D) := L.cross hf pf ht hD hD (by simp [PSD.zero])
    _ ≤ t * envelope a (D+F) := by
      gcongr
      exact (sub_le_self _ (L.range hD).1).trans (L.envelope_bound (hD.add hf))
    _ = _ := by unfold t F; ring


structure Compression (A : StarSubalgebra ℝ (Mat n)) (X : Rect n κ ι)
    (Φ : Sq n ι → Sq n κ) : Prop where
  over : Over A X
  herm {D : Sq n ι} : Herm A D → Herm A (Φ D)
  add (D E : Sq n ι) : Φ (D+E) = Φ D + X * E * Xᴴ

lemma Laws.compression [DecidableEq ι] (L : Laws A a V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Type} [Fintype κ] {X : Rect n κ ι} {Φ},
      Compression A X Φ → ∀ {D E M}, Herm A D → Herm A E →
      envelope a (Φ (D+1)) ≤ M → envelope a (Φ (E+1)) ≤ M →
      dist (V.v (Φ D)) (V.v (Φ E)) ≤ C * M * dist D E := by
  obtain ⟨C,hC,h⟩ := L.compression_bound (ι := ι)
  refine ⟨C,hC,?_⟩
  intro κ _ X Φ hc D E M hD hE hDM hEM
  have aux {D E} (hd : Herm A D) (he : Herm A E) (hm : envelope a (Φ (D+1)) ≤ M) :
      V.v (Φ D) - V.v (Φ E) ≤ C * M * dist D E := by
    refine (h hc.over (hc.herm hd) (hc.herm he) (hd.sub he) ?_).trans ?_
    · rw [sub_eq_iff_eq_add', ← hc.add]; simp
    · rw [← hc.add, dist_eq_norm]
      gcongr
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨aux hD hE hDM, dist_comm E D ▸ aux hE hD hEM⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
