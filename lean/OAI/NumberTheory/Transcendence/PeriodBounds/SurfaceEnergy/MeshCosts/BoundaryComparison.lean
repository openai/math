module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AnnularExtension
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.BoundaryLaw
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricFields

/-!
# Boundary law from the ring comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Band
universe u

variable {X : Type u} [MetricSpace X] [Space X] {B C : Form X}

omit [Space X] in
lemma BoundaryDependence.swap {ι : Type} {M : Mesh ι} {f k} (hb : BoundaryDependence B C M f k) :
    BoundaryDependence C B M f k := by
  refine ⟨hb.1, fun e he => ?_⟩
  obtain ⟨g,hg,hm,hn,hs⟩ := hb.2 e he
  exact ⟨g,hg,hn,hm,hs⟩

lemma pad_sum [CuspComparison.{u}] [CompleteSpace X] [Nonempty X] (h : B.Local)
    {ι : Type} [Fintype ι] {M : Mesh ι} {f k : ι → ℂ → X}
    (hf : ∀ i, Thick (f i)) (hk : ∀ i, Thick (k i)) (hb : BoundaryDependence B C M f k) :
    signed B M f - signed B M k =
    ∑ i, M.sign i * (B.total (skirt (f i) (k i)) pad - B.total (skirt (k i) (k i)) pad) := by
  let t (e : Edge ι) := toll B M e (f e.1) (k e.1) - toll B M e (k e.1) (k e.1)
  have neg (e) : t e = -t (M.twin e) := by
    by_cases he : e ∈ M.rim
    · rw [M.fixed he]
      have z : t e = 0 :=
        sub_eq_zero.mpr (toll_eq h (hf _) (hk _) (hk _) (hk _) isometry_id
          (fun _ _ _ _ => .of_forall fun _ => rfl) (fun s hs => ⟨hb.1 e he s hs,rfl⟩))
      rw [z,neg_zero]

    obtain ⟨g,hg,hm,_,hs⟩ := hb.2 e he
    unfold t
    rw [neg_sub', ← toll_rev, ← toll_rev B M _ _ _]
    refine congrArg₂ (· - ·)
      (toll_eq h (hf _) (hk _) (hf _) (hk _) hg hm ?_)
      (toll_eq h (hk _) (hk _) (hk _) (hk _) hg hm ?_)
    · intro s ht
      rw [Mesh.rev_side]
      exact hs s ht
    · intro s ht
      rw [Mesh.rev_side]
      exact ⟨(hs s ht).2,(hs s ht).2⟩
  have sum_eq : ∑ e, t (M.twin e) = ∑ e, t e := M.invol.bijective.sum_comp _
  have sum_neg : ∑ e, t e = -(∑ e, t (M.twin e)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun e _ => neg e)
  have zero : ∑ e, t e = 0 := by linarith
  rw [signed,signed,tsum_fintype,tsum_fintype,← Finset.sum_sub_distrib,
    ← add_zero (∑ i, (M.sign i * B.total (f i) patch - M.sign i * B.total (k i) patch)), ← zero, Fintype.sum_prod_type t, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp [t]
  rw [mul_sub, pad_total h _ _ (hf _) (hk _), pad_total h _ _ (hk _) (hk _),
    Finset.sum_sub_distrib]
  ring

lemma change_local [WSpace X] [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    [FieldRecovery.Echo.{u}] [CuspComparison.{u}]
    (h : B.Valid) (h' : C.Valid)
    {U K : Set ℂ} (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    {f g : ℂ → X} (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
    (hm : EqOn g f (U \ K)) :
    B.total g K - B.total f K = C.total g K - C.total f K := by
  obtain ⟨S, _, _, _, _, t, ht⟩ := FieldRecovery.Echo.tile.{u} K hk
  obtain ⟨F,hF,hx⟩ := FieldRecovery.Echo.extend hu hk hs t ht hf
  obtain ⟨_,_,_,_,he⟩ := FieldRecovery.Echo.replace hu hk hs t ht hf hg hm hF hx
  have e := (he B h).symm.trans (he C h')
  rw [FieldRecovery.diff, FieldRecovery.diff, cost_int h.toLocal hu hg hs hk, cost_int h.toLocal hu hf hs hk,
    cost_int h'.toLocal hu hg hs hk, cost_int h'.toLocal hu hf hs hk] at e
  linarith

theorem Hoop.of_prerequisites [CuspComparison.{u}] [FieldRecovery.Echo.{u}] : Hoop.{u} where
  law h h' := by
    intro ι _ M f k _ _ hf hk hb
    let := Fintype.ofFinite ι
    have a : ∀ i, Thick (f i) := fun i => ⟨_,hf i⟩
    have b : ∀ i, Thick (k i) := fun i => ⟨_,hk i⟩
    rw [pad_sum h.toLocal a b hb, pad_sum h'.toLocal a b hb.swap]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [change_local h h' isOpen_univ pad_compact (subset_univ _)
      (skirt_lip (b i) (b i)) (skirt_lip (a i) (b i)) (skirt_far _ _)]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
