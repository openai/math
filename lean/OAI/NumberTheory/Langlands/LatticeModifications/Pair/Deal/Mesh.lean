module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubScalar
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Choosing refining meshes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

open Filter
open scoped Ac Topology

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]
  {d : Deal x y M} {bank : Bank S} {g : Booth x} {b : Booth y} {Ω : M}

namespace Good

variable (hd : d.Good bank)
include hd

omit hd in
theorem sub_price {C D : Ac} [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF C D} (h : F.Scales 1) {z : C} (U : Sb z) :
    len D (F.sub U).quot = len C U.quot := by
  apply add_left_cancel (a := (len D).sb (F.sub U))
  rw [Length.sb_add_quot, h.sb_eq, Length.sb_add_quot, h.len_eq]

omit hd
variable (hx : x.real.Scales 1)
include hx

private theorem deficit_stage (i j) (p : Finpartition Ω) :
    d.deficit i j p = d.mass i j Ω -
      len x.coeff (Stage (fun a => x.real.sub (d.ker i j a)) p) := by
  simp [deficit, Stage, Length.apply_bipro, sub_price hx]
  rw [← Finset.sum_attach]

variable (hl : d.Lifts)
include hl
theorem deficit_nonneg_of (i j) (p : Finpartition Ω) : 0 ≤ d.deficit i j p := by
  obtain ⟨_, hu⟩ := hl j Ω
  rw [deficit_stage hx]
  exact sub_nonneg.mpr ((hu.assembly i).stage_le p)

theorem tendsto_deficit_of [LengthComplete x.coeff] (i j) :
    Tendsto (d.deficit (Ω := Ω) i j) atBot (𝓝 0) := by
  obtain ⟨_, hu⟩ := hl j Ω
  simp_rw [show d.deficit (Ω := Ω) i j = fun p => _ from funext (deficit_stage hx i j)]
  simpa using (tendsto_const_nhds (x := d.mass i j Ω)).sub (hu.assembly i).tendsto_stage_len

omit hx hl
include hd

theorem deficit_nonneg (i j) (p : Finpartition Ω) : 0 ≤ d.deficit i j p :=
  deficit_nonneg_of hd.left.scale hd.lifts i j p

theorem tendsto_deficit (i j) :
    Tendsto (d.deficit (Ω := Ω) i j) atBot (𝓝 0) := by
  have := hd.left_complete
  exact tendsto_deficit_of hd.left.scale hd.lifts i j

theorem error_nonneg (p : Finpartition Ω) : 0 ≤ d.error g b p :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => hd.deficit_nonneg ..

variable (hg : g.Good) (hb : b.Good)
include hg hb

theorem deficit_le_error (i j) (p : Finpartition Ω) :
    d.deficit (g.idx i) (b.idx j) p ≤ d.error g b p := by
  have := hg.projects.ok.finite
  have := hb.projects.ok.finite
  let := Fintype.ofFinite g.Label
  let := Fintype.ofFinite b.Label
  simp only [error, finsum_eq_sum_of_fintype]
  exact (Finset.single_le_sum (fun _ _ => hd.deficit_nonneg ..) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, d.deficit (g.idx i) (b.idx j) p)
       (fun _ _ => Finset.sum_nonneg fun _ _ => hd.deficit_nonneg ..)
      (Finset.mem_univ i))

theorem tendsto_error :
    Tendsto (d.error (Ω := Ω) g b) atBot (𝓝 0) := by
  have := hg.projects.ok.finite
  have := hb.projects.ok.finite
  let := Fintype.ofFinite g.Label
  let := Fintype.ofFinite b.Label
  unfold error
  simpa [finsum_eq_sum_of_fintype] using tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hd.tendsto_deficit (Ω := Ω) (g.idx i) (b.idx j)

end Good

/-- Diagonal choice of a mesh. Useful also for comparing two given meshes:
use the auxiliary condition to refine both at each step. -/
theorem choose_seq {A I : Type*} [Preorder A] [IsCodirectedOrder A] [Nonempty A] [Finite I]
    {f : I → A → ℝ}
    (hf : ∀ i, Tendsto (f i) atBot (𝓝 0))
    {g : ℕ → A → Prop} (hg : ∀ n, ∀ᶠ p in atBot, g n p) :
    ∃ π : ℕ → A, Antitone π ∧ (∀ i, Tendsto (f i ∘ π) atTop (𝓝 0)) ∧ ∀ n, g n (π n) := by
  obtain ⟨u, _, up, uh⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have step (n) (p : A) : ∃ q, q ≤ p ∧ g n q ∧ ∀ i, dist (f i q) 0 < u n :=
    ((eventually_le_atBot p).and ((hg n).and
      (eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hf i) _ (up n)))).exists
  choose w hw using step
  let π : ℕ → A := Nat.rec (w 0 (Classical.ofNonempty)) fun n a => w (n+1) a
  have has n : g n (π n) ∧ ∀ i, dist (f i (π n)) 0 < u n := by
    cases n <;> exact (hw _ _).2
  refine ⟨π, antitone_nat_of_succ_le fun n => (hw _ _).1, fun i => ?_, fun n => (has n).1⟩
  exact Metric.tendsto_nhds.mpr fun ε hε =>
    (uh.eventually (gt_mem_nhds hε)).mono fun n hn => ((has n).2 i).trans hn

theorem Good.fine_with (hd : d.Good bank) (hg : g.Good) (hb : b.Good)
    {f : ℕ → Finpartition Ω → Prop} (hf : ∀ n, ∀ᶠ p in atBot, f n p) :
    ∃ π, d.Fine g b π ∧ ∀ n, f n (π n) := by
  obtain ⟨π, hm, ht, h⟩ := choose_seq (fun (_ : Unit) => hd.tendsto_error hg hb) hf
  exact ⟨π, ⟨hm, ht ()⟩, h⟩

theorem Good.mesh_fine (hd : d.Good bank) (hg : g.Good) (hb : b.Good) :
    d.Fine g b (d.mesh g b Ω) := by
  apply Classical.epsilon_spec
  obtain ⟨π, hp, _⟩ := hd.fine_with (Ω := Ω) hg hb fun _ => eventually_true _
  exact ⟨π, hp⟩

theorem Good.fine_from (hd : d.Good bank) (hg : g.Good) (hb : b.Good) (p : Finpartition Ω) :
    ∃ π, d.Fine g b π ∧ π 0 = p := by
  obtain ⟨π, h, h'⟩ := hd.fine_with hg hb fun _ => eventually_le_atBot p
  refine ⟨Function.update π 0 p, ⟨antitone_nat_of_succ_le ?_, h.2.congr' ?_⟩, by simp⟩
  · intro n
    cases n with
    | zero => simpa using h' 1
    | succ n => simpa using h.1 (Nat.le_succ n.succ)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.update_of_ne hn.ne']

/-- Common fine mesh refining two sequences termwise. -/
theorem Good.fine_both (hd : d.Good bank) (hg : g.Good) (hb : b.Good)
    (π π' : ℕ → Finpartition Ω) :
    ∃ σ, d.Fine g b σ ∧ ∀ n, σ n ≤ π n ∧ σ n ≤ π' n :=
  hd.fine_with hg hb fun _ => (eventually_le_atBot _).and (eventually_le_atBot _)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
