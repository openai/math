module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.RankDrop
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# PSH through rank drop, proof

The fixed-row-count normalized price tends to zero (exp form)
at rank drop: hub growth can be estimated on a smaller row
space. Thus volume including through rank drop is upper
semicontinuous, by the infimum formula.

Harmonic comparison now reduces to the previous SubharmonicLimit result:
cut off a neighborhood of the singular set missing the
high-value compact set, and use SubharmonicLimit on what's left.

Includes adaptations from PeriodRelations/Schanuel/{Presentation/Borne,
Presentation/MetricFlow, Schanuel.Disk.Maximum}.
Compare PadicLogarithms.Structure.Block for similar rank movement.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Mural

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Filter Topology
open scoped Classical Matrix

variable (b : VolumeData) (m : PortLayout)
  {X : Type} [Fintype X] [Nonempty X]

private lemma eq_coat (g : Gen X) (h : ℝ) :
    coat b g.portLayout h g.mat = Real.exp (g.fee b h) := by
  rw [Gen.fee_eq, Real.exp_sub, Thermal.exp_log _ _ g.vec_ne]
  rfl

private lemma nn (A : Matrix X m.port ℂ) (h : ℝ) :
    0 ≤ coat b m h A := div_nonneg (b.price.nonneg ..) (Real.exp_pos _).le

open scoped Matrix.Norms.L2Operator in
private lemma fade {Y : Type} [Fintype Y] [Nonempty Y] (g : Gen Y)
    (A : Matrix X Y ℂ) (lt : Fintype.card Y < Fintype.card X) :
    Tendsto (fun h => coat b g.portLayout h (A * g.mat)) atTop (𝓝 0) := by
  let d := Real.log (Fintype.card Y) - Real.log (Fintype.card X)
  have dn : d < 0 :=
    sub_neg.mpr (Real.log_lt_log (by positivity) (by exact_mod_cast lt))
  have e : Tendsto (fun h => (h+b.t/2)*d) atTop atBot :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_mul_const_of_neg dn
  have f : Tendsto (fun h =>
      ‖A‖ ^ b.t * Real.exp (g.fee b h) * Real.exp ((h+b.t/2)*d)) atTop (𝓝 0) := by
    simpa using ((g.tends_fee b).rexp.const_mul (‖A‖ ^ b.t)).mul
      (Real.tendsto_exp_atBot.comp e)
  refine squeeze_zero (nn _ _ _) (fun h => ?_) f
  rw [← eq_coat]
  unfold coat
  have p := b.price.kernel_left (tp_site (b.hub h) A)
    ((op_iff ..).mpr le_rfl) g.portLayout.bank g.mat
  rw [Real.rpow_zero, one_mul] at p
  refine (div_le_div_of_nonneg_right p (Real.exp_pos _).le).trans ?_
  unfold d
  rw [mul_sub,Real.exp_sub, ← mul_div_assoc, mul_assoc, div_mul_cancel₀ _ (Real.exp_pos _).ne']
  exact le_rfl

private lemma fades (Y : Type) [Fintype Y] (A : Matrix X m.port ℂ)
    (r : Fintype.card Y = A.rank) (lt : Fintype.card Y < Fintype.card X) :
    Tendsto (fun h => coat b m h A) atTop (𝓝 0) := by
  obtain ⟨R,S,rfl⟩ := (MatrixApprox.rank_le_iff_factor A).mp r.ge
  rcases isEmpty_or_nonempty Y with e|e
  · have eq : vec (R * S) = 0 := by
      ext
      simp [vec,Matrix.mul_apply]
    simpa only [coat,eq,b.price.zero,zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0))
  exact fade b ⟨m,S,S.surjective_mulVec_iff_rank.mpr
    (le_antisymm S.rank_le_card_height (r.le.trans (Matrix.rank_mul_le_right ..)))⟩ R lt

private lemma limit (A : Matrix X m.port ℂ) :
    Tendsto (fun h => coat b m h A) atTop (𝓝 (gloss b m A)) := by
  unfold gloss
  split
  · next p =>
      exact ((Gen.tends_fee ⟨m,A,p⟩ b).rexp).congr (fun h => (eq_coat ..).symm)
  · next p =>
      apply fades b m (Fin A.rank) A (by simp)
      rw [Fintype.card_fin]
      exact lt_of_le_of_ne A.rank_le_card_height (mt A.surjective_mulVec_iff_rank.mpr p)

private lemma le (A : Matrix X m.port ℂ) (h : ℝ) :
    gloss b m A ≤ coat b m h A := by
  unfold gloss
  split
  · next p => exact (Real.exp_le_exp.mpr (Gen.vol_le ⟨m,A,p⟩ b h)).trans (eq_coat ..).ge
  · exact nn ..

private lemma usc : UpperSemicontinuous (gloss b m (X := X)) := by
  intro A r hr
  obtain ⟨h,hh⟩ := ((limit b m A).eventually (gt_mem_nhds hr)).exists
  have c : Continuous (coat b m (X := X) h) :=
    ((b.price.continuous _).comp (by unfold vec; fun_prop)).div_const _
  exact (c.continuousAt.eventually (gt_mem_nhds hh)).mono
    (fun _ e => lt_of_le_of_lt (le ..) e)

omit [Nonempty X] in
private lemma nice : IsOpen { A : Matrix X m.port ℂ | Surj A } := by
  have e (A : Matrix X m.port ℂ) : Surj A ↔
      ∃ f : Fin (Fintype.card X) → X, ∃ g, (A.submatrix f g).det ≠ 0 :=
    (A.surjective_mulVec_iff_rank.trans
      (A.rank_le_card_height.ge_iff_eq.symm)).trans (A.le_rank_iff_minor _)
  simp_rw [e, Set.ofPred_exists]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_ne_fun (by fun_prop) continuous_const

open Set InnerProductSpace

variable {s : Set ℂ} (A : ℂ → Matrix X m.port ℂ) (hc : ContinuousOn A s)
  (hd : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) (interior s))

include hc hd

omit [Nonempty X] in
private lemma dsh (h : ∀ z ∈ s, Surj (A z)) :
    SubharmonicLimit (fun z => Real.log (gloss b m (A z))) s := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact (SubharmonicLimit.const 0).congr fun _ e => e.elim
  let M z := if z ∈ s then A z else A x
  have he : s.EqOn M A := fun _ hz => ite_eq_left hz
  have hs z : Surj (M z) := by unfold M; split; exact h _ ‹_›; exact h _ hx
  refine (Gen.dsh_vol b m hs (by have := hc.congr he; intros; fun_prop)
    (fun i j => (hd i j).congr fun z hz => by rw [he (interior_subset hz)])).congr ?_
  intro z hz
  dsimp only
  rw [← he hz,gloss,dite_eq_left (hs _),Real.log_exp]

private lemma mp (hs : IsCompact s)
    {g : ℂ → ℝ} (cg : ContinuousOn g s) (hg : HarmonicOnNhd g (interior s))
    (bd : ∀ z ∈ frontier s, gloss b m (A z) ≤ Real.exp (g z)) :
    ∀ z ∈ s, gloss b m (A z) ≤ Real.exp (g z) := by
  let high := s ∩ {z | Real.exp (g z) ≤ gloss b m (A z)}
  let bad := {z | z ∈ s ∧ ¬ Surj (A z)}
  have c₁ : IsClosed high := by
    have h : UpperSemicontinuous (fun p : Matrix X m.port ℂ × ℝ =>
        gloss b m p.1 + -Real.exp p.2) :=
      ((usc b m).comp continuous_fst).add
        continuous_snd.rexp.neg.upperSemicontinuous
    simpa [high,preimage, ← sub_eq_add_neg] using
      (hc.prodMk cg).preimage_isClosed_of_isClosed hs.isClosed (h.isClosed_preimage 0)
  have c₂ : IsClosed bad :=
    hc.preimage_isClosed_of_isClosed hs.isClosed (nice m).isClosed_compl
  obtain ⟨u,hu,e₁,e₂⟩ := normal_exists_closure_subset c₁ c₂.isOpen_compl (by
    intro z hz h
    exact (Real.exp_pos (g z)).not_ge (hz.2.trans (by rw [gloss,dite_eq_right h.2])))
  let K := s ∩ closure u
  have k := hs.inter_right (isClosed_closure (s := u))
  have l : K ⊆ s := inter_subset_left
  have surj : ∀ z ∈ K, Surj (A z) := fun _ hz =>
    of_not_not fun h => e₂ hz.2 ⟨hz.1,h⟩
  have pos : ∀ z ∈ K, 0 < gloss b m (A z) := by
    intro z hz; rw [gloss,dite_eq_left (surj z hz)]; exact Real.exp_pos _
  have e : ∀ z ∈ frontier K, Real.log (gloss b m (A z)) ≤ g z := by
    intro z hz
    have zk := k.isClosed.frontier_subset hz
    apply (Real.log_le_iff_le_exp (pos _ zk)).mpr
    by_contra! h
    apply h.not_ge
    apply bd z
    refine ⟨subset_closure zk.1,fun zi => hz.2 ?_⟩
    unfold K; rw [interior_inter]
    exact ⟨zi,interior_maximal subset_closure hu (e₁ ⟨zk.1,h.le⟩)⟩
  have d := dsh b m A (hc.mono l)
    (fun i j => (hd i j).mono (interior_mono l)) surj
  intro z hz
  by_contra! h
  have zk : z ∈ K := ⟨hz,subset_closure (e₁ ⟨hz,h.le⟩)⟩
  exact h.not_ge ((Real.log_le_iff_le_exp (pos z zk)).mp
    (d.le_harmonic k (cg.mono l) (fun _ hz => hg _ (interior_mono l hz)) e z zk))

omit hc hd

public theorem lacquer : MuralPSH :=
  fun b m _ _ _ => ⟨limit b m,usc b m,dsh b m,fun h A c d => mp b m A c d h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Mural
