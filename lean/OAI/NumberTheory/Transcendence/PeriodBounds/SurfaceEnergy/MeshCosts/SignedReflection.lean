module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ReflectionLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SmoothMetrics
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DisjointUnions

/-!
# Applying reflection to signed families

Including area bound on the closed contribution, *Arithmetic estimates* lines 7130–33.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

namespace Scroll

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    {ι : Type} [Finite ι] {p : Scroll X ι} {a b : ℝ}

lemma Sewn.owed [ConformalMeshes] (h : p.Sewn) {L} (hf : FaceLip L p.f) :
    ∃ a, p.Owes a := by
  obtain ⟨M,en,hc,hfit⟩ := h
  obtain ⟨_,_,_,_,_,hr,F,hF⟩ := ConformalMeshes.house hc smooth_flat hfit
  exact ⟨_,.mk hr en F hf hF⟩

variable [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] [MeshGluing.Principle.{u}]

lemma Owes.unique (ha : p.Owes a) (hb : p.Owes b) : a = b := by
  obtain ⟨hr,en,F,hf,hF⟩ := ha
  obtain ⟨hr',en',G,_,hG⟩ := hb
  exact (MeshGluing.Principle.law hr hr' hf hF hG).invariant (en'.trans en.symm)

lemma Owes.rev [ConformalMeshes] (h : p.Owes a) : p.rev.Owes (-a) := by
  have revSewn := h.sewn.rev
  obtain ⟨hr,en,F,hf,hF⟩ := h
  obtain ⟨M,en',hc,hfit⟩ := revSewn
  obtain ⟨_,_,_,_,_,hr',G,hG⟩ := ConformalMeshes.house hc smooth_flat hfit
  rw [(MeshGluing.Principle.law hr hr' hf hF hG).odd, neg_neg]
  · exact .mk hr' en' G hf hG
  · exact en'.trans (congrArg (fun x i => !x i) en.symm)

lemma Owes.neg_le_energy [ConformalMeshes] (h : p.Owes a) {g : Cloth ι}
    (hg : Cloth.Smooth g) :
    -a ≤ MeshGluing.charge g p.f := by
  obtain ⟨M,en,hc,hfit⟩ := h.sewn
  obtain ⟨_,hf⟩ := h.lip
  obtain ⟨_,_,_,_,_,hr,F,hF⟩ := ConformalMeshes.house hc hg hfit
  rw [h.unique (.mk hr en F hf hF)]
  linarith only [ENNReal.toReal_nonneg (a := SurfaceEnergy.cost F)]

lemma Owes.abs_energy [ConformalMeshes] (h : p.Owes a) {g : Cloth ι}
    (hg : Cloth.Smooth g) :
    |a| ≤ MeshGluing.charge g p.f :=
  abs_le'.mpr ⟨(neg_neg a).symm.trans_le (h.rev.neg_le_energy hg), h.neg_le_energy hg⟩

lemma Owes.bound [ConformalMeshes] [AreaApproximation.{u}] (h : p.Owes a) :
    |a| ≤ ∑' i, mapArea (p.f i) patch := by
  let := Fintype.ofFinite ι
  obtain ⟨_,hf⟩ := h.lip
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (Fintype.card ι + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose g hg hle using fun i => AreaApproximation.melt (hf i) hd
  apply (h.abs_energy (smooth_iff.mpr hg)).trans
  rw [MeshGluing.charge, tsum_fintype, tsum_fintype]
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hle i).trans
  rw [Finset.sum_add_distrib]
  gcongr
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold δ
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

end Scroll

theorem Register.of_prerequisites [ConformalMeshes] [AreaApproximation.{u}] [MeshGluing.Principle.{u}] [Weld.{u}] :
    Register.{u} where
  records _ := {
    owed := fun h => h.owed
    bound := fun h => h.bound
    unique := fun h => h.unique
    rev := fun h => h.rev
    comp := Weld.comp
    plus := Weld.plus
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
