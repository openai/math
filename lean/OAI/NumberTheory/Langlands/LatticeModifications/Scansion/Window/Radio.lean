module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Smooth

/-!
# Continuous relations admit *step* approximants with exact coinvariant cancellation

On any fixed finite list of oriented unit cycles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Window

open MeasureTheory Filter
open scoped _root_.Topology
open Finset
open CategoryTheory AG Space
open Classical

variable {V W D : Type*}
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Smooth sub-representation in a continuous coefficient presentation. -/
structure Radio {G : Type*} [_root_.Group G] [TopologicalSpace G]
    (ι : V →ₗ[ℂ] W) (σ : G →* Module.End ℂ V)
    (ρ : G →* Module.End ℂ W) (ev : D → W →ₗ[ℂ] ℂ) : Prop extends Playable ρ where
  sep (w : W) : (∀ d, ev d w = 0) → w = 0
  test (d : D) : Continuous (ev d)
  inj : Function.Injective ι
  smooth (v : V) : IsLocallyConstant fun g => σ g v
  inter (g : G) (v : V) : ι (σ g v) = ρ g (ι v)
  dense : DenseRange ι

variable {I M : Type*} [Fintype I] [AddCommGroup M] [Module ℂ M]


private lemma approximated {Y : Type*} [DecidableEq Y] (p : I → Y) (f : I → V →ₗ[ℂ] M)
    (ι : V →ₗ[ℂ] W) (w : I → W) (u : I → ℕ → V)
    (hu : ∀ i, Tendsto (fun m => ι (u i m)) atTop (𝓝 (w i)))
    (h : ∀ i, ∃ v : ℕ → V, Tendsto (fun m => ι (v m)) atTop (𝓝 0) ∧
      ∀ m, f i (v m) = ∑ j with p j = p i, f j (u j m)) :
    ∃ v : I → ℕ → V, (∀ i, Tendsto (fun m => ι (v i m)) atTop (𝓝 (w i))) ∧
      ∀ m, ∑ i, f i (v i m) = 0 := by
  choose r hr he using h
  let c (y : Y) : ℂ := (#{i | p i = y} : ℂ)⁻¹
  refine ⟨fun i m => u i m - c (p i) • r i m, fun i => ?_, fun m => ?_⟩
  · simp only [map_sub, map_smul]
    simpa only [smul_zero, sub_zero] using (hu i).sub ((hr i).const_smul (c (p i)))
  simp only [map_sub, map_smul, he]
  have ht (i : I) (hi : i ∈ univ) : p i ∈ univ.image p := mem_image_of_mem p hi
  rw [← sum_fiberwise_of_maps_to ht]
  apply sum_eq_zero
  intro y hy
  rw [sum_sub_distrib, sub_eq_zero]
  symm
  rw [sum_congr (g := fun _ => c y • ∑ j with p j = y, f j (u j m))
    rfl (by intro i hi; rw [(mem_filter.mp hi).2]), sum_const]
  have pos : 0 < #{i | p i = y} := card_pos.mpr (by
    obtain ⟨i,hi,e⟩ := mem_image.mp hy; exact ⟨i, mem_filter.mpr ⟨hi,e⟩⟩)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  unfold c
  rw [mul_inv_cancel₀ (by exact_mod_cast pos.ne'), one_smul]

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
  [ChowBM k] {F : Window p k n E} {a : ℕ}
  [BMLaws (Space k)] [CycleAPI k] [Good (pt k)]
  {ι : V →ₗ[ℂ] W} {σ : F.Group →* Module.End ℂ V}
  {ρ : F.Group →* Module.End ℂ W} {ev : D → W →ₗ[ℂ] ℂ}
  {μ : Measure F.Group}
  {f : ∀ a, CH (F.part a) →+ (V →ₗ[ℂ] M)}


variable [CompleteSpace W] [IsFiniteMeasureOnCompacts μ]

omit [BMLaws (Space k)] [CycleAPI k] [Good (pt k)] in
private lemma Radio.fade (h : Radio ι σ ρ ev) (hr : F.Ready)
    (x : I → (F.part a).Pt) (w : I → W) (u : I → ℕ → V)
    (hu : ∀ i, Tendsto (fun m => ι (u i m)) atTop (𝓝 (w i)))
    (y : (F.part a).Pt)
    (hw : ∀ d, F.audible μ (fun g => ρ g) ev x w y d = 0)
    (v : ℕ → V)
    (hv : ∀ m d, ev d (ι (v m)) =
      F.audible μ (fun g => σ g) (fun d => ev d ∘ₗ ι) x (u · m) y d) :
    Tendsto (fun m => ι (v m)) atTop (𝓝 0) := by
  let L (i : I) := h.beat μ (hr.note_step (x i) y)
  have test (z : I → W) (d : D) :
      ev d (∑ i, L i (z i)) = F.audible μ (fun g => ρ g) ev x z y d := by
    unfold L
    rw [map_sum]
    simp only [h.beat_test _ _ _ _ (h.test d),smul_eq_mul]
    rfl
  have zero : ∑ i, L i (w i) = 0 :=
    h.sep _ (fun d => (test w d).trans (hw d))
  rw [← zero]
  refine (tendsto_finsetSum univ (fun i _ =>
    (h.beat_continuous μ (hr.note_step (x i) y)).continuousAt.tendsto.comp (hu i))).congr
      (fun m => ?_)
  change ∑ i, L i (ι (u i m)) = ι (v m)
  rw [← sub_eq_zero]
  refine h.sep _ fun d => ?_
  rw [map_sub, sub_eq_zero, hv, test (fun i => ι (u i m))]
  simp only [audible,LinearMap.comp_apply,h.inter]


variable [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant]

/-- On the same finite list, if the continuous weights give a family cycle cancellation,
one can approximate *those weights themselves* by weight lists, each list giving exact
cancellation in the smooth coinvariant measurement. -/
theorem Covariant.radio (hc : F.Covariant (fun g => σ g) f) (hr : F.Ready)
    (h : Radio ι σ ρ ev)
    (x : I → (F.part a).Pt) (w : I → W)
    (hw : ∀ i d, F.audible μ (fun g => ρ g) ev x w (x i) d = 0) :
    ∃ v : I → ℕ → V, (∀ i, Tendsto (fun m => ι (v i m)) atTop (𝓝 (w i))) ∧
      ∀ m, ∑ i, f a (cl _ (x i)) (v i m) = 0 := by
  have hu (i : I) : ∃ u : ℕ → V, Tendsto (fun m => ι (u m)) atTop (𝓝 (w i)) := by
    obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (h.dense (w i))
    choose v hv using hz
    exact ⟨v,ht.congr fun _ => (hv _).symm⟩
  choose u hu using hu
  refine approximated (fun i => zone F.Group F.site (x i)) _ ι w u hu ?_
  have he : Clear μ (fun g => σ g) (fun d => ev d ∘ₗ ι) Set.univ :=
    clear_smooth μ _ _ h.smooth (fun v hv =>
      h.inj ((h.sep _ hv).trans (map_zero _).symm))
  intro i
  choose v ht hv using fun m => hc.eliminate hr he x (u · m) (x i)
  have lim := h.fade hr x w u hu _ (hw i) v ht
  let q := F.note (x i) (x i) 1
  let d : ℂ := μ.real {g | g • F.site (x i) = F.site (x i)}
  have eq : (1 : F.Group) • F.site (x i) = F.site (x i) := one_smul ..
  have hq : q ≠ 0 := by
    rw [show q = _ from note_hit eq]
    exact_mod_cast (hr.tr_weight_pos _ _).ne'
  have hd : d ≠ 0 := by
    unfold d
    exact_mod_cast ((hr.kernel a).positive (μ:=μ) (x i)).ne'
  refine ⟨fun m => (q*d)⁻¹ • v m, ?_, fun m => ?_⟩
  · simp only [map_smul]
    simpa only [smul_zero] using lim.const_smul (q*d)⁻¹
  rw [map_smul, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  have h0 := hc.align hr ℓ (v m) eq
  rw [map_one,Module.End.one_apply,hv,map_smul] at h0
  rw [map_sub,sub_eq_zero,map_smul, ← h0]
  simp only [smul_eq_mul]
  rw [← mul_assoc q, inv_mul_cancel_left₀ (mul_ne_zero hq hd)]

end OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Window
