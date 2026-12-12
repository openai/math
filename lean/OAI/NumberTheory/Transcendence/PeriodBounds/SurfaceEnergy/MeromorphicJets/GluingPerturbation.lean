module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.BoundedFunctions
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.UnitApproximation

/-!
# Perturbing the immersion gluing equation on Banach spaces

Mathlib open mapping tools; compare PeriodRelations.Adelic.SurfaceSolve.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

private lemma perturb {X Y : Type} [NormedAddCommGroup X] [NormedRing Y]
    [NormedSpace ℂ X] [NormedAlgebra ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    (T q : X →L[ℂ] Y) (h : Function.Surjective T) (bound : ∀ x, ‖q x‖ ≤ ‖x‖) :
    ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ β > (0:ℝ), ∀ p : Y, ‖p‖ ≤ δ →
      ∀ y : Y, ‖y‖ ≤ β → ∃ x, ‖x‖ ≤ ε ∧ T x - p * q x = y := by
  have hr := LinearMap.range_eq_top.mpr h
  let i := T.nonlinearRightInverseOfSurjective hr
  obtain ⟨δ,d,g⟩ := exists_between (inv_pos.mpr
    (show 0 < (i.nnnorm:ℝ) from T.nonlinearRightInverseOfSurjective_nnnorm_pos hr))
  refine ⟨δ,d,fun ε e => ⟨_,mul_pos (sub_pos.mpr g) e,fun p hp y hy => ?_⟩⟩
  have ha : ApproximatesLinearOn (fun x => T x - p * q x) T univ ⟨δ,d.le⟩ := by
    intro x _ z _
    dsimp only
    rw [sub_sub_sub_comm (T x), ← mul_sub, ← map_sub, ← map_sub, sub_sub_cancel_left, norm_neg]
    exact (norm_mul_le ..).trans (mul_le_mul hp (bound _) (norm_nonneg _) d.le)
  obtain ⟨x,hx,h⟩ := ha.surjOn_closedBall_of_nonlinearRightInverse i (b := 0) e.le
    (subset_univ _) (show y ∈ _ by simpa using! hy)
  exact ⟨x,mem_closedBall_zero_iff.mp hx,h⟩

open ContinuousLinearMap in
private lemma coupled {X Y I : Type} [NormedAddCommGroup X] [NormedRing Y]
    [NormedSpace ℂ X] [NormedAlgebra ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    (L : I → Y →L[ℂ] ℂ) (F : I → X →L[ℂ] ℂ) (q : X →L[ℂ] Y) (hq : ∀ x, ‖q x‖ ≤ ‖x‖)
    (h : ∀ y, ∃ x, ∀ i, L i y = F i x) :
    ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ β > (0:ℝ), ∀ p : Y, ‖p‖ ≤ δ →
      ∀ y : Y, ‖y‖ ≤ β → ∃ x, ‖x‖ ≤ ε ∧ ∀ i, L i (y + p * q x) = F i x := by
  let G : Submodule ℂ (Y × X) :=
    { carrier := {s | ∀ i, L i s.1 = F i s.2}
      zero_mem' := by simp
      add_mem' := fun hs ht i => by simp [hs i, ht i]
      smul_mem' := fun c _ hs i => by simp [hs i] }
  have : IsClosed (G : Set (Y × X)) := by
    change IsClosed {s : Y × X | ∀ i, L i s.1 = F i s.2}
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  have : CompleteSpace G := IsClosed.completeSpace_coe (s := (G : Set (Y × X)))
  let T := (fst ℂ Y X).comp G.subtypeL
  let J := (snd ℂ Y X).comp G.subtypeL
  have ht : Function.Surjective T := fun y => let ⟨x,e⟩ := h y; ⟨⟨(y,x),e⟩,rfl⟩
  have hj (s) : ‖J s‖ ≤ ‖s‖ := le_max_right _ _
  obtain ⟨δ,d,h'⟩ := perturb T (q.comp J) ht (fun s => (hq _).trans (hj s))
  refine ⟨δ,d,fun ε e => ?_⟩
  obtain ⟨β,b,hβ⟩ := h' ε e
  refine ⟨β,b,fun p hp y hy => ?_⟩
  obtain ⟨s,hs,he⟩ := hβ p hp y hy
  have he' : y + p * q (J s) = T s := (sub_eq_iff_eq_add.mp he).symm
  exact ⟨J s,(hj s).trans hs,fun i => he'.symm ▸ s.property i⟩

open BoundedFunctions

/-- A matched outside and inside correction. -/
def Stitch (c : Tile S) (v : Set ℂ) (k y : ℂ → ℂ) (h : S → ℂ) (q : ℂ → ℂ) : Prop :=
  ∀ z ∈ v, y z = deriv (h ∘ c) z - k z * q z

/-- The gluing equation is solvable with factor k. -/
def CarryBound (c : Tile S) (U : Set S) (D A v : Set ℂ) (k : ℂ → ℂ) : Prop :=
  ∀ y : BoundedFunctions A, ∃ (h : BoundedFunctions U) (q : BoundedFunctions D), Stitch c v k (tap y) (tap h) (tap q)

variable [IsSurface S] {c : Tile S} {U : Set S} {D A v : Set ℂ} {k : ℂ → ℂ}

def Tiny (A : Set ℂ) (p : ℂ → ℂ) (δ : ℝ) : Prop :=
  ∀ z ∈ A, AnalyticAt ℂ p z ∧ ‖p z‖ ≤ δ

lemma Tiny.rep {δ : ℝ} {p : ℂ → ℂ} (h : Tiny A p δ) (d : 0 ≤ δ) :
    ∃ a : BoundedFunctions A, EqOn (tap a) p A ∧ ‖a‖ ≤ δ :=
  BoundedFunctions.extend d (fun z hz => holAt_iff_analyticAt.mpr (h z hz).1) (fun z hz => (h z hz).2)

open ContinuousLinearMap in
lemma CarryBound.stable (hs : CarryBound c U D A v k) (hU : IsOpen U)
    (had : A ⊆ D) (hva : v ⊆ A)
    (hv : ∀ z ∈ v, z ∈ c.source ∧ c z ∈ U) :
    ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ β > (0:ℝ),
      ∀ k', Tiny A (k'-k) δ → ∀ y, Tiny A y β →
        ∃ (h : BoundedFunctions U) (q : BoundedFunctions D), ‖h‖ ≤ ε ∧ ‖q‖ ≤ ε ∧ Stitch c v k' y (tap h) (tap q) := by
  let L (i : v) : BoundedFunctions A →L[ℂ] ℂ := ev i.val
  let F (i : v) : BoundedFunctions U × BoundedFunctions D →L[ℂ] ℂ :=
    (spray hU (hv _ i.property).1 (hv _ i.property).2).comp (fst ℂ (BoundedFunctions U) (BoundedFunctions D)) -
      k i • ((ev i.val).comp (snd ℂ (BoundedFunctions U) (BoundedFunctions D)))
  let q := (incl had).comp (snd ℂ (BoundedFunctions U) _)
  have rel : ∀ y, ∃ x, ∀ i, L i y = F i x := fun y =>
    let ⟨h,q,hq⟩ := hs y; ⟨(h,q),fun i => hq _ i.property⟩
  obtain ⟨δ,d,hd⟩ := coupled L F q (fun _ => le_max_right ..) rel
  refine ⟨δ,d,fun ε e => ?_⟩
  obtain ⟨β,b,hb⟩ := hd ε e
  refine ⟨β,b,fun k' hk y hy => ?_⟩
  obtain ⟨p,he,hp⟩ := hk.rep d.le
  obtain ⟨w,hf,hw⟩ := hy.rep b.le
  obtain ⟨x,hx,eq⟩ := hb p hp w hw
  refine ⟨_,_,(max_le_iff.mp hx).1,(max_le_iff.mp hx).2,fun z hz => ?_⟩
  have e' : tap w z + tap p z * tap x.2 z =
      deriv (tap x.1 ∘ c) z - k z * tap x.2 z := eq ⟨z,hz⟩
  rw [hf (hva hz), he (hva hz), Pi.sub_apply] at e'
  linear_combination e'

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
