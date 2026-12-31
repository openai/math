module

public import OAI.NumberTheory.Langlands.Schatten.Dual
import OAI.NumberTheory.Langlands.ProjectiveTensorConvergence

/-! # Strong continuity of operator actions -/

@[expose] public section

noncomputable section

open scoped ENNReal
open ContinuousLinearMap

namespace OAI.NumberTheory.Langlands.Schatten

universe u v

variable {𝕜 : Type u} {E : Type v} {F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {ι : Type*}

open Filter Topology

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {l : Filter ι}

section

variable {A B : Type*}
  [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]

theorem tendsto_apply_of_bounded {f : ι → A →L[𝕜] B} (hb : ∃ C, ∀ᶠ i in l, ‖f i‖ ≤ C)
    {a : ι → A} {x : A} {y : B}
    (ha : Tendsto a l (𝓝 x)) (hx : Tendsto (fun i => f i x) l (𝓝 y)) :
    Tendsto (fun i => f i (a i)) l (𝓝 y) := by
  obtain ⟨C, hC⟩ := hb
  have h : Tendsto (fun i => C * dist (a i) x) l (𝓝 0) := by
    simpa using (ha.dist (show Tendsto (fun _ => x) l (𝓝 x) from tendsto_const_nhds)).const_mul C
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  have h' := h.add hx
  rw [add_zero] at h'
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hC.mono fun i hi => ?_) h'
  refine (dist_triangle _ (f i x) _).trans (add_le_add_left ?_ _)
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact (f i).le_of_opNorm_le hi _

theorem bounded_clm (F : A →L[𝕜] B) {a : ι → A} (ha : ∃ C, ∀ᶠ i in l, ‖a i‖ ≤ C) :
    ∃ C, ∀ᶠ i in l, ‖F (a i)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ha
  exact ⟨_, hC.mono fun i hi =>
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))⟩

end

theorem HS.induction_on {P : HS 𝕜 E F → Prop} (T : HS 𝕜 E F)
    (rank_one : ∀ y x, P (rankOne 𝕜 y x))
    (add : ∀ A B, P A → P B → P (A + B)) (closed : IsClosed {T | P T}) : P T := by
  have h0 : P 0 := by simpa using rank_one 0 0
  exact closed.mem_of_tendsto (T.hasSum_rankOne (basis 𝕜 E))
    (Eventually.of_forall fun s => Finset.sum_induction _ P add h0 fun _ _ => rank_one _ _)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]

namespace TC

variable {t : ι → TC 𝕜 E F} {T : TC 𝕜 E F}

theorem tendsto_clm {f : ι → TC 𝕜 E F →L[𝕜] A} {g : TC 𝕜 E F →L[𝕜] A}
    (hb : ∃ C, ∀ᶠ i in l, ‖f i‖ ≤ C)
    (h : ∀ y x, Tendsto (fun i => f i (rankOne 𝕜 y x)) l (𝓝 (g (rankOne 𝕜 y x))))
    (ht : Tendsto t l (𝓝 T)) :
    Tendsto (fun i => f i (t i)) l (𝓝 (g T)) := by
  refine tendsto_apply_of_bounded hb ht ?_
  exact induction_on T h (fun _ _ hx hy => by simpa only [map_add] using hx.add hy)
    (isClosed_setOf_tendsto_clm hb g)

theorem postcomp_rankOne (S : F →L[𝕜] G) (y : F) (x : E) :
    postcomp _ _ _ _ S (rankOne 𝕜 y x) = rankOne 𝕜 (S y) x := by
  apply StrongerNorm.Space.ext
  rw [val_postcomp, val_rankOne, val_rankOne, InnerProductSpace.comp_rankOne]

omit [CompleteSpace F] in
theorem precomp_rankOne (S : G →L[𝕜] E) (y : F) (x : E) :
    precomp _ _ _ _ S (rankOne 𝕜 y x) = rankOne 𝕜 y (S.adjoint x) := by
  apply StrongerNorm.Space.ext
  rw [val_precomp, val_rankOne, val_rankOne, InnerProductSpace.rankOne_comp]

theorem tendsto_postcomp {s : ι → F →L[𝕜] G} {S : F →L[𝕜] G}
    (hb : ∃ C, ∀ᶠ i in l, ‖s i‖ ≤ C)
    (hs : ∀ y, Tendsto (fun i => s i y) l (𝓝 (S y)))
    (ht : Tendsto t l (𝓝 T)) :
    Tendsto (fun i => postcomp _ _ _ _ (s i) (t i)) l (𝓝 (postcomp _ _ _ _ S T)) := by
  refine tendsto_clm (bounded_clm _ hb) (fun y x => ?_) ht
  simp only [postcomp_rankOne]
  have hc := ((rankOne (F := G) 𝕜).flip x).continuous.continuousAt.tendsto.comp (hs y)
  simpa only [Function.comp_def, flip_apply] using hc

theorem tendsto_precomp {s : ι → G →L[𝕜] E} {S : G →L[𝕜] E}
    (hb : ∃ C, ∀ᶠ i in l, ‖s i‖ ≤ C)
    (hs : ∀ x, Tendsto (fun i => (s i).adjoint x) l (𝓝 (S.adjoint x)))
    (ht : Tendsto t l (𝓝 T)) :
    Tendsto (fun i => precomp _ _ _ _ (s i) (t i)) l (𝓝 (precomp _ _ _ _ S T)) := by
  refine tendsto_clm (bounded_clm _ hb) (fun y x => ?_) ht
  simp only [precomp_rankOne]
  exact (rankOne 𝕜 y).continuous.continuousAt.tendsto.comp (hs x)

end TC

namespace HS

variable {t : ι → HS 𝕜 E F} {T : HS 𝕜 E F}

theorem tendsto_clm {f : ι → HS 𝕜 E F →L[𝕜] A} {g : HS 𝕜 E F →L[𝕜] A}
    (hb : ∃ C, ∀ᶠ i in l, ‖f i‖ ≤ C)
    (h : ∀ y x, Tendsto (fun i => f i (rankOne 𝕜 y x)) l (𝓝 (g (rankOne 𝕜 y x))))
    (ht : Tendsto t l (𝓝 T)) :
    Tendsto (fun i => f i (t i)) l (𝓝 (g T)) := by
  refine tendsto_apply_of_bounded hb ht ?_
  exact induction_on T h (fun _ _ hx hy => by simpa only [map_add] using hx.add hy)
    (isClosed_setOf_tendsto_clm hb g)

theorem postcomp_rankOne (S : F →L[𝕜] G) (y : F) (x : E) :
    postcomp _ _ _ _ S (rankOne 𝕜 y x) = rankOne 𝕜 (S y) x := by
  apply StrongerNorm.Space.ext
  rw [val_postcomp, val_rankOne, val_rankOne, InnerProductSpace.comp_rankOne]

theorem precomp_rankOne (S : G →L[𝕜] E) (y : F) (x : E) :
    precomp _ _ _ _ S (rankOne 𝕜 y x) = rankOne 𝕜 y (S.adjoint x) := by
  apply StrongerNorm.Space.ext
  rw [val_precomp, val_rankOne, val_rankOne, InnerProductSpace.rankOne_comp]

theorem tendsto_postcomp {s : ι → F →L[𝕜] G} {S : F →L[𝕜] G}
    (hb : ∃ C, ∀ᶠ i in l, ‖s i‖ ≤ C)
    (hs : ∀ y, Tendsto (fun i => s i y) l (𝓝 (S y)))
    (ht : Tendsto t l (𝓝 T)) :
    Tendsto (fun i => postcomp _ _ _ _ (s i) (t i)) l (𝓝 (postcomp _ _ _ _ S T)) := by
  refine tendsto_clm (bounded_clm _ hb) (fun y x => ?_) ht
  simp only [postcomp_rankOne]
  have hc := ((rankOne (F := G) 𝕜).flip x).continuous.continuousAt.tendsto.comp (hs y)
  simpa only [Function.comp_def, flip_apply] using hc

theorem tendsto_precomp {s : ι → G →L[𝕜] E} {S : G →L[𝕜] E}
    (hb : ∃ C, ∀ᶠ i in l, ‖s i‖ ≤ C)
    (hs : ∀ x, Tendsto (fun i => (s i).adjoint x) l (𝓝 (S.adjoint x)))
    (ht : Tendsto t l (𝓝 T)) :
    Tendsto (fun i => precomp _ _ _ _ (s i) (t i)) l (𝓝 (precomp _ _ _ _ S T)) := by
  refine tendsto_clm (bounded_clm _ hb) (fun y x => ?_) ht
  simp only [precomp_rankOne]
  exact (rankOne 𝕜 y).continuous.continuousAt.tendsto.comp (hs x)

end HS

theorem tendsto_trace_comp {s : ι → F →L[𝕜] E} {S : F →L[𝕜] E}
    (hb : ∃ C, ∀ᶠ i in l, ‖s i‖ ≤ C)
    (hs : ∀ y x, Tendsto (fun i => inner 𝕜 x (s i y)) l (𝓝 (inner 𝕜 x (S y))))
    {t : ι → TC 𝕜 E F} {T : TC 𝕜 E F} (ht : Tendsto t l (𝓝 T)) :
    Tendsto (fun i => trace (s i ∘L (t i).val)) l (𝓝 (trace (S ∘L T.val))) := by
  simp only [← TC.pairing_apply]
  exact TC.tendsto_clm (bounded_clm _ hb)
    (fun y x => by simpa only [TC.pairing_rankOne] using hs y x) ht

end OAI.NumberTheory.Langlands.Schatten
