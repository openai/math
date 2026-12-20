module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Matrices
public import OAI.NumberTheory.RankCircuits.LT.Arch.Rough

/-!
# Entrywise regularity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜]

local notation "M" => Fin 2 → Fin 2 → 𝕜

/-- Smooth enough to obtain a local Lipschitz estimate. -/
def Glossy {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : GL2 𝕜 → F) : Prop :=
  ∀ g, ∃ F' : M → F, ContDiffAt ℝ 1 F' (show M from mat g) ∧ ∀ᶠ x in 𝓝 g, f x = F' (mat x)

private def entries (g : GL2 𝕜) : M := mat g

@[local fun_prop]
private lemma continuous_entries : Continuous (entries (𝕜 := 𝕜)) := continuous_mat

private def cross (p : M × M) : M :=
  fun i j ↦ p.1 i 0 * p.2 0 j + p.1 i 1 * p.2 1 j

private lemma entries_mul (g h : GL2 𝕜) : entries (g*h) = cross (entries g, entries h) := by
  funext i j
  simp [entries, cross, Matrix.mul_apply, Fin.sum_univ_two]

private lemma cross_contDiff : ContDiff ℝ 1 (cross (𝕜 := 𝕜)) := by
  unfold cross; fun_prop

private lemma entries_dist (g : GL2 𝕜) :
    dist (entries g) (entries 1) ≤ Amp.fluct g := by
  rw [dist_eq_norm]
  simp_rw [pi_norm_le_iff_of_nonneg (Amp.fluct_nonneg g)]
  intro i j
  change ‖mat g i j - mat 1 i j‖ ≤ Amp.fluct g
  have := norm_nonneg (g.a-1)
  have := norm_nonneg g.b
  have := norm_nonneg g.c
  have := norm_nonneg (g.d-1)
  fin_cases i <;> fin_cases j <;> simp [Amp.fluct] <;> linarith

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : GL2 𝕜 → F}

lemma Glossy.continuous (h : Glossy f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨s, hs, e⟩ := h g
  exact (hs.continuousAt.comp continuous_entries.continuousAt).congr (e.mono fun _ ↦ Eq.symm)

private lemma Glossy.local_estimate (hf : Glossy f) (g : GL2 𝕜) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : GL2 𝕜 × GL2 𝕜 in 𝓝 (1,g),
      ‖f (p.1⁻¹*p.2) - f p.2‖ ≤ C * Amp.fluct p.1 := by
  obtain ⟨s, hs, e⟩ := hf g
  have h : ContDiffAt ℝ 1 (s ∘ cross) (entries 1, entries g) :=
    ContDiffAt.comp _ (by rw [← entries_mul, one_mul]; exact hs) cross_contDiff.contDiffAt
  obtain ⟨C,U,hU,L⟩ := h.exists_lipschitzOnWith
  refine ⟨C, C.2, ?_⟩
  have hx : Tendsto Prod.snd (𝓝 ((1:GL2 𝕜),g)) (𝓝 g) := continuous_snd.continuousAt
  have hy : Tendsto (fun p ↦ p.1⁻¹ * p.2) (𝓝 ((1:GL2 𝕜),g)) (𝓝 g) := by
    simpa using! (continuous_fst.inv.mul continuous_snd).tendsto ((1:GL2 𝕜),g)
  have he := (continuous_entries.tendsto g).comp hy
  filter_upwards [hy.eventually e, hx.eventually e, (tendsto_const_nhds.prodMk_nhds he) hU,
    (((continuous_entries.comp continuous_fst).tendsto ((1:GL2 𝕜),g)).prodMk_nhds he) hU]
    with ⟨u,x⟩ ey ex my mx
  dsimp at ey ex
  simp only [mem_preimage, Function.comp_apply] at my mx
  have b := L.dist_le_mul _ my _ mx
  simp only [Function.comp_apply, ← entries_mul, one_mul, mul_inv_cancel_left,
    Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at b
  rw [ey, ex, ← dist_eq_norm]
  exact b.trans (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le (entries_dist u)) C.2)

lemma Glossy.estimate (hf : Glossy f) {K : Set (GL2 𝕜)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 (1:GL2 𝕜), ∀ x ∈ K,
      ‖f (u⁻¹*x) - f x‖ ≤ C * Amp.fluct u := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, .of_forall fun _ _ h ↦ h.elim⟩
  · rintro s t h ⟨c,hc,b⟩
    exact ⟨c,hc,b.mono fun _ h' _ hx ↦ h' _ (h hx)⟩
  · rintro s t ⟨c,hc,b⟩ ⟨d,hd,e⟩
    refine ⟨max c d, hc.trans (le_max_left ..), ?_⟩
    filter_upwards [b,e] with u hu hu' x hx
    rcases hx with h|h
    · exact (hu x h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Amp.fluct_nonneg _))
    · exact (hu' x h).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Amp.fluct_nonneg _))
  · intro g _
    obtain ⟨c,hc,b⟩ := hf.local_estimate g
    rw [nhds_prod_eq] at b
    obtain ⟨s,hs,t,ht,h⟩ := mem_prod_iff.mp b
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, c, hc,
      (eventually_mem_set.mpr hs).mono fun u hu x hx ↦ h (a := (u,x)) ⟨hu,hx⟩⟩

lemma glossy_const (c : F) : Glossy (fun _ : GL2 𝕜 ↦ c) :=
  fun _ ↦ ⟨fun _ ↦ c, contDiffAt_const, .of_forall fun _ ↦ rfl⟩

lemma Glossy.prodMk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : GL2 𝕜 → E} (hf : Glossy f) (ht : Glossy t) : Glossy (fun x ↦ (f x, t x)) := by
  intro g
  obtain ⟨s,hs,b⟩ := hf g
  obtain ⟨u,hu,c⟩ := ht g
  exact ⟨_, hs.prodMk hu, (b.and c).mono fun _ h ↦ Prod.ext h.1 h.2⟩

lemma Glossy.post {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : Glossy f) (q : F → E) (hq : ∀ g, ContDiffAt ℝ 1 q (f g)) :
    Glossy (fun x ↦ q (f x)) := by
  intro g
  obtain ⟨s,hs,b⟩ := hf g
  specialize hq g
  rw [b.self_of_nhds] at hq
  exact ⟨_, hq.comp (entries g) hs, b.mono fun _ ↦ congrArg q⟩

end

lemma glossy_normdet : Glossy (fun g : GL2 𝕜 ↦ ‖(det g : 𝕜)‖) := by
  have hd : Glossy (fun g : GL2 𝕜 ↦ (det g : 𝕜)) := fun g ↦
    ⟨fun m ↦ m 0 0 * m 1 1 - m 0 1 * m 1 0, by fun_prop, .of_forall val_det⟩
  exact hd.post norm (fun g ↦ contDiffAt_id.norm 𝕜 (det g).ne_zero)

lemma glossy_radial : Glossy (radial (𝕜 := 𝕜)) := by
  have h : Glossy (fun g : GL2 𝕜 ↦ ‖g.a‖^2 + ‖g.b‖^2 + (‖g.c‖^2 + ‖g.d‖^2)) :=
    fun g ↦ ⟨fun m ↦ ‖m 0 0‖^2 + ‖m 0 1‖^2 + (‖m 1 0‖^2 + ‖m 1 1‖^2),
      by
        apply ContDiffAt.add
        all_goals apply ContDiffAt.add
        all_goals apply ContDiffAt.norm_sq 𝕜; fun_prop, .of_forall fun _ ↦ rfl⟩
  exact (h.prodMk glossy_normdet).post (fun p ↦ p.1 / p.2)
    (fun g ↦ contDiffAt_fst.div contDiffAt_snd (det_norm_pos g).ne')

lemma glossy_depth : Glossy (depth (𝕜 := 𝕜)) :=
  glossy_normdet.post (fun x ↦ dim 𝕜 / 2 * Real.log x)
    (fun g ↦ contDiffAt_const.mul (contDiffAt_id.log (det_norm_pos g).ne'))

lemma glossy_recipe (h : Knob) (p : Profile) {α : GL2 𝕜 → ℂ} (hα : Glossy α) :
    Glossy (recipe h p α) := by
  have hc := glossy_depth (𝕜 := 𝕜) |>.post h.curve
    (fun _ ↦ (h.curve_smooth.of_le (by simp)).contDiffAt)
  have hp := glossy_radial (𝕜 := 𝕜) |>.post p
    (fun _ ↦ (p.smooth.of_le (by simp)).contDiffAt)
  exact ((hc.prodMk hp).prodMk hα).post
    (fun x ↦ Complex.ofRealCLM x.1.1 * Complex.ofRealCLM x.1.2 * x.2) (by intro; fun_prop)

lemma glossy_spin : Glossy spin := by
  let cast := Complex.ofRealCLM
  have n : Glossy (fun g : GL2 ℝ ↦
      cast g.a + cast g.d + (cast g.c - cast g.b) * Complex.I) :=
    fun _ ↦ ⟨fun m ↦ cast (m 0 0) + cast (m 1 1) + (cast (m 1 0) - cast (m 0 1)) * Complex.I,
      by fun_prop, .of_forall fun _ ↦ rfl⟩
  refine (n.prodMk glossy_normdet).post (fun x ↦ x.1 / cast (Real.sqrt x.2)) (fun g ↦ ?_)
  simp only [cast, Complex.ofRealCLM_apply, div_eq_mul_inv, ← Complex.ofReal_inv]
  apply ContDiffAt.mul contDiffAt_fst
  refine cast.contDiff.comp_contDiffAt _ (f := fun x : ℂ × ℝ ↦ (Real.sqrt x.2)⁻¹) ?_
  exact (contDiffAt_snd.sqrt (det_norm_pos g).ne').inv
    (Real.sqrt_pos.mpr (det_norm_pos g)).ne'

lemma glossy_onPos {α : GL2 ℝ → ℂ} (h : Glossy α) : Glossy (onPos α) := by
  intro g
  by_cases hp : g ∈ pos ℝ
  · obtain ⟨s,hs,e⟩ := h g
    refine ⟨s,hs,?_⟩
    filter_upwards [e, Components.clopen_pos.2.mem_nhds hp] with x hx hx'
    rw [onPos, ite_eq_left (pos_real.mp hx'), hx]
  · refine ⟨fun _ ↦ 0, contDiffAt_const, ?_⟩
    filter_upwards [Components.clopen_pos.1.isOpen_compl.mem_nhds hp] with x hx
    rw [onPos, ite_eq_right (mt pos_real.mpr hx)]

end Arch
end OAI.NumberTheory.RankCircuits.LT
