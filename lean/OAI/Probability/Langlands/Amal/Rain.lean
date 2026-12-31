module

public import OAI.Probability.Langlands.Amal.Grid.Loom
public import OAI.Probability.Langlands.Amal.Disjoint
public import OAI.Probability.Langlands.GridSpectrum

/-!
# Exchangeable grid and criterion for collapse
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Filter MeasureTheory

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Abel A] [Measured A]
local notation "K" => Cube S A

open Grid
open GridSpectrum (Square reindex threshold)

theorem project_trans (f g : ℕ ↪ ℕ) (z : K) :
    project f (project g z) = project (f.trans g) z := by
  refine cube_ext fun t => ?_
  rw [obs_project,obs_project,obs_project]
  suffices (t.push (color f)).push (color g) = t.push (color (f.trans g)) from by rw [this]
  rw [Test.push,Test.push,Test.push]
  dsimp only
  rw [push_push,show (color g).comp (color f) = (color (Λ := Λ) (f.trans g)) from
    MonoidHom.ext fun x => (color_trans f g x).symm]

def rain (t : Test S A) (z : K) : Square ℝ :=
  fun i j => obs t (project (cell i j) z)

@[fun_prop] theorem measurable_rain (t : Test S A) : Measurable (rain t) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    ((continuous_obs t).comp (continuous_project (cell i j))).measurable

theorem reindex_rain (f g : ℕ ↪ ℕ) (t : Test S A) (z : K) :
    reindex f g (rain t z) = rain t (project (rewire f g) z) := by
  ext i j
  simp [rain,reindex,project_trans,cell_rewire]

namespace Shower

variable [Tensor A] [TensorMeasured A] (d : Shower Λ A)

def grid (t : Test S A) : Measure (Square ℝ) := d.s.μ.map (rain t)

instance (t : Test S A) : IsProbabilityMeasure (d.grid t) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rain t).aemeasurable).mpr inferInstance

include d in
theorem rain_probed (t : Test S A) : Measurable[probed] (rain t) := by
  let : MeasurableSpace K := probed
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    obs_measurable d.compr (t.push (color (cell i j)))

variable (t : Test (Slots Λ ℕ) A)

theorem grid_apply {U : Set (Square ℝ)} (h : MeasurableSet U) :
    d.grid t U = d.s.μ (rain t ⁻¹' U) :=
  Measure.map_apply (measurable_rain t) h

omit [Tensor A] [TensorMeasured A] in
private theorem rain_pre (f g : ℕ ↪ ℕ) (U : Set (Square ℝ)) :
    rain t ⁻¹' (reindex f g ⁻¹' U) = project (rewire f g) ⁻¹' (rain t ⁻¹' U) := by
  ext z
  simp [reindex_rain]

theorem grid_reindex (f g : ℕ ↪ ℕ) {U : Set (Square ℝ)} (h : MeasurableSet U) :
    d.grid t (reindex f g ⁻¹' U) = d.grid t U := by
  rw [grid_apply _ _ (h.preimage (GridSpectrum.measurable_reindex f g)),grid_apply _ _ h,
    rain_pre,d.same _ (d.rain_probed t h)]

theorem exchangeable : GridSpectrum.Exchangeable (d.grid t) := by
  intro f g
  ext U h
  rw [Measure.map_apply (GridSpectrum.measurable_reindex f g) h]
  exact d.grid_reindex t f.toEmbedding g.toEmbedding h

theorem dissociated : GridSpectrum.Dissociated (d.grid t) := by
  intro f f' g g' hf hg
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V h k
  rw [grid_reindex _ _ f g h,grid_reindex _ _ f' g' k]

  rw [grid_apply _ _ ((h.preimage (GridSpectrum.measurable_reindex ..)).inter
      (k.preimage (GridSpectrum.measurable_reindex ..))),
    grid_apply _ _ h,grid_apply _ _ k,Set.preimage_inter,rain_pre,rain_pre]
  exact d.independent (disjoint_rewire hf hg) (d.rain_probed t h) (d.rain_probed t k)

/-- Hypothesis for the rigidity criterion. -/
def Rigid : Prop :=
  ∀ (t : Test S A) (u : ℝ), 0 < u → u ≤ 1 →
    d.grid t {s | threshold u s 0 0 ≠ threshold u s 1 0} = 0

namespace Rigid

variable {d} {u : ℝ}

theorem change_one (h : d.Rigid) (hu : 0 < u) (hu' : u ≤ 1)
    (c : ℕ) {f g : ℕ ↪ ℕ} (he : ∀ i ≠ c, f i = g i) :
    ∀ᵐ z ∂d.s.μ, u ≤ obs t (project f z) ↔ u ≤ obs t (project g z) := by
  by_cases he' : f c = g c
  · have e : f = g := by ext i; by_cases hi : i = c; exact hi ▸ he'; exact he i hi
    simp [e]
  obtain ⟨a,b,hf,hg⟩ := change_square c he' he
  let s := t.push (color b)
  let V : Set (Square ℝ) := {x | threshold u x 0 0 ≠ threshold u x 1 0}
  have hm : MeasurableSet V := by
    apply (measurableSet_eq_fun _ _).compl <;> fun_prop

  let U : Set K := {z | ¬ (u ≤ obs t (project f z) ↔ u ≤ obs t (project g z))}
  have hmU : MeasurableSet[probed] U := by
    let : MeasurableSpace K := probed
    have m (i : ℕ ↪ ℕ) : MeasurableSet {z | u ≤ obs t (project i z)} :=
      obs_measurable d.compr (t.push (color i)) measurableSet_Ici
    exact ((m f).iff (m g)).compl
  have ha : project a ⁻¹' U = rain s ⁻¹' V := by
    ext z
    change ¬ (_ ↔ _) ↔ decide (u ≤ obs t (project b (project (cell 0 0) z))) ≠
      decide (u ≤ obs t (project b (project (cell 1 0) z)))
    simp [project_trans,hf,hg]
  change d.s.μ U = 0
  rw [← d.same a hmU,ha,← grid_apply _ _ hm]
  exact h s u hu hu'

end Rigid

end Shower

omit [Abel A] [Measured A] in
theorem Colors.same {X Y : A} {s : Set ℕ} {f : Arr S X Y} (h : Colors s f)
    {e d : ℕ ↪ ℕ} (he : ∀ i ∈ s, e i = d i) :
    push (color e) f = push (color d) f := by
  induction h with
  | add => simp [*]
  | @atom x hx a =>
    rw [push_atom,push_atom]
    congr 1
    apply Slots.ext
    intro i
    by_cases hi : i ∈ e '' s
    · obtain ⟨k,hk,rfl⟩ := hi
      rw [row_color,he k hk,row_color]

    · have one {p : ℕ ↪ ℕ} (hp : i ∉ p '' s) : ((color p) x).row i = 1 := by
        by_cases h : i ∈ Set.range p
        · obtain ⟨k,rfl⟩ := h
          rw [row_color]; exact row_out fun m => hp ⟨k,hx m,rfl⟩
        exact row_out_color _ _ h
      rw [one hi, one]
      rintro ⟨k,hk,rfl⟩
      exact hi ⟨k,hk,he k hk⟩

namespace Shower.Rigid

variable [Tensor A] [TensorMeasured A] {d : Shower Λ A}

set_option backward.isDefEq.respectTransparency.types false in
theorem change_block (h : d.Rigid) (t : Test S A) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∀ᵐ z ∂d.s.μ, u ≤ obs t (project evens z) ↔ u ≤ obs t (project odds z) := by
  let p (n : ℕ) : ℕ ↪ ℕ :=
    ⟨fun i => if i<n then 2*i+1 else 2*i, by intro i j; dsimp only; split_ifs <;> omega⟩
  obtain ⟨s,-,hs,c⟩ := (colors_univ t.f).finite
  obtain ⟨n,hn⟩ := hs.bddAbove
  have ht : t.push (color (p (n+1))) = t.push (color odds) := by
    rw [Test.push,Test.push,c.same (d := odds) (fun i hi => ite_eq_left (Nat.lt_succ_of_le (hn hi)))]
  simp_rw [obs_project odds,← ht,← obs_project]
  generalize (n+1) = m
  induction m with
  | zero => rw [show p 0 = evens from by ext; simp [p]]; simp

  | succ m ih =>
    have he : ∀ i ≠ m, p m i = p (m+1) i := by intro i hi; simp [p]; split_ifs <;> omega
    filter_upwards [ih, h.change_one t hu hu' m he] with z h₁ h₂
    exact h₁.trans h₂

private theorem le (h : d.Rigid) (t : Test S A)
    {x y} (hx : x ∈ d.s.μ.support) (hy : y ∈ d.s.μ.support) :
    obs t x ≤ obs t y := by
  by_contra! hl
  obtain ⟨u,h₁,h₂⟩ := exists_between hl
  let E := {z | u ≤ obs t z}
  let F := {z | obs t z < u}
  have pe : 0 < d.s.μ E := (Measure.mem_support_iff_forall x).mp hx _
    ((continuous_obs t).continuousAt (le_mem_nhds h₂))
  have pf : 0 < d.s.μ F := (Measure.mem_support_iff_forall y).mp hy _
    ((continuous_obs t).continuousAt (gt_mem_nhds h₁))
  have hzero : d.s.μ (project evens ⁻¹' E ∩ project odds ⁻¹' F) = 0 := by
    have hc := h.change_block t ((obs_nonneg _ _).trans_lt h₁)
      (h₂.le.trans (obs_le_one _ _))
    rw [ae_iff] at hc
    refine measure_mono_null ?_ hc
    exact fun z hz he => (not_lt_of_ge (he.mp hz.1)) hz.2
  rw [d.independent eo_disjoint (E := E) (F := F) (obs_measurable d.compr t measurableSet_Ici)
    (obs_measurable d.compr t measurableSet_Iio)] at hzero
  exact mul_ne_zero pe.ne' pf.ne' hzero

theorem collapse (h : d.Rigid) : ∃ z, ∀ᵐ y ∂d.s.μ, y = z := by
  obtain ⟨z,hz⟩ := d.s.full.exists
  exact ⟨z,d.s.full.mono (fun y hy => cube_ext (fun t => le_antisymm (h.le t hy hz) (h.le t hz hy)))⟩

end Shower.Rigid

end OAI.Probability.Langlands.Amal
