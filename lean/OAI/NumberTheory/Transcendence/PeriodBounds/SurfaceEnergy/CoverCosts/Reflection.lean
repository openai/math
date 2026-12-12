module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.ClosedEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.VaryingFrames
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Metric

/-!
# Reflection for fields

Density and primitive laws via MeshCosts and closed-cost agreement.
Also finite-family additivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
open MeshCosts MeshGluing
open scoped unitInterval
universe u

/-! ## Arithmetic and finite families -/

section
variable {j k : ℝ≥0∞} {a b : ℝ} {r s : Prop}

private theorem mirror_of (hj : j ≠ ⊤) (hk : k ≠ ⊤)
    (ho : r → j.toReal - a = -(k.toReal - b))
    (hi : s → j.toReal - a = k.toReal - b) :
    Mirror j k a b r s :=
  ⟨hj, hk, fun h => by linarith [ho h],
    ho, hi, fun h e => (ENNReal.toReal_eq_toReal_iff' hj hk).mp (by linarith [hi h])⟩

private theorem mirror_div (h : Mirror j k a b r s) (d : ℕ) (hd : 0 < d) :
    Mirror (j / d) (k / d) (a / d) (b / d) r s := by
  refine mirror_of (ENNReal.div_ne_top h.finite (by positivity))
    (ENNReal.div_ne_top h.finite' (by positivity)) (fun hr => ?_) (fun hs => ?_)
  · rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ← sub_div, ← sub_div, h.odd hr, neg_div]
  · rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ← sub_div, ← sub_div, h.invariant hs]

private theorem Marks.div (h : Marks j a b) (d : ℕ) (hd : 0 < d) :
    Marks (j / d) (a / d) (b / d) :=
  ⟨ENNReal.div_ne_top h.finite (by positivity),
    by rw [ENNReal.toReal_div, ENNReal.toReal_natCast, h.identity, add_div]⟩

end

theorem Archipelago.of_prerequisites : Archipelago where
  marks {ι} _ {j a b} h := by
    let := Fintype.ofFinite ι
    simp only [tsum_fintype]
    have hf := fun i (_ : i ∈ Finset.univ) => (h i).finite
    refine ⟨ENNReal.sum_ne_top.mpr hf, ?_⟩
    rw [ENNReal.toReal_sum hf, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i).identity)
  mirror {ι} _ {j k a b r s} h := by
    let := Fintype.ofFinite ι
    simp only [tsum_fintype]
    have hj := fun i (_ : i ∈ Finset.univ) => (h i).finite
    have hk := fun i (_ : i ∈ Finset.univ) => (h i).finite'
    apply mirror_of (ENNReal.sum_ne_top.mpr hj) (ENNReal.sum_ne_top.mpr hk)
    all_goals
      rw [ENNReal.toReal_sum hj, ENNReal.toReal_sum hk,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      intro H
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => (h i).odd (H i)
    exact Finset.sum_congr rfl fun i _ => (h i).invariant (H i)
  convex {ι} _ {j} h s t r := by
    let := Fintype.ofFinite ι
    simp only [tsum_fintype, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h i s t r
  mean {ι} _ {j o r} hr h := by
    let := Fintype.ofFinite ι
    simp only [tsum_fintype]
    have hf z hz i (_ : i ∈ Finset.univ) := (h i).finite z hz
    have e (z : Circle) := ENNReal.toReal_sum (hf (o + r * (z : ℂ))
      (by simp [mem_closedBall, dist_eq_norm, abs_of_pos hr]))
    refine ⟨fun z hz => ENNReal.sum_ne_top.mpr (hf z hz), ?_, ?_⟩
    · simp_rw [e]
      exact integrable_finsetSum _ (fun i _ => (h i).integrable)
    simp_rw [e]
    rw [ENNReal.toReal_sum (hf o (by simpa using hr.le)), integral_finsetSum]
    exacts [Finset.sum_le_sum fun i _ => (h i).le, fun i _ => (h i).integrable]

/-! ## Lift pins -/

section
variable {U S ι : Type} [TopologicalSpace U] [TopologicalSpace S]
    {q : U → S} {ℓ : ι → ℂ → U} {p : ι → ℂ → S}
    {X : Type u} [MetricSpace X]
    {f : U → X}

private theorem flows [CuspComparison.{u}] [Scale.{u,u}]
    {ρ : deck q →* (X ≃ᵢ X)} {B : Form X}
    (hq : Reg q) (hl : Lifts p q ℓ) (hf : Equivariant ρ f)
    {L : ℝ≥0} (hlip : FaceLip L (branchFace f ℓ))
    (hb : B.Local) (hi : ∀ γ, B.MapsTo B (ρ γ)) :
    Flows p q ℓ f B := by
  have density (i) {D : Set ℂ} (hd : IsOpen D) (hd' : D ⊆ patch)
      {k : ℂ → U} (hk : ContinuousOn k D) (he : EqOn (q ∘ k) (p i) D) :
      ∀ᵐ z ∂volume.restrict D,
        B.beta (f ∘ k) z = B.beta (branchFace f ℓ i) z ∧
        ∀ g, dirichlet g (f ∘ k) z = dirichlet g (branchFace f ℓ i) z := by
    have hm : Match B B (branchFace f ℓ i) (f ∘ k) D := by
      intro z hz
      obtain ⟨γ,hγ⟩ := hq.transitive ((hl.eq i (hd' hz)).trans (he hz).symm)
      refine ⟨_, (ρ γ).isometry, hi γ, ?_⟩
      obtain ⟨_, hv, hz', inj⟩ := hq.cover.isLocalHomeomorph.isLocallyInjective (k z)
      have c : ContinuousOn (γ.val ∘ ℓ i) D :=
        γ.val.continuous.comp_continuousOn ((hl.continuous i).mono hd')
      filter_upwards [hk.continuousAt (hd.mem_nhds hz) (hv.mem_nhds hz'),
        c.continuousAt (hd.mem_nhds hz) (hv.mem_nhds (by simpa [hγ])),
        hd.mem_nhds hz] with w hw hw' hw''
      have e : k w = γ.val (ℓ i w) := inj hw hw'
        ((he hw'').trans ((deck_act γ _).trans (hl.eq i (hd' hw''))).symm)
      exact (congrArg f e).trans (hf γ _)
    filter_upwards [hm.beta hb hd (fun _ _ => ⟨_, _, self_mem_nhdsWithin, (hlip i).mono hd'⟩),
      ae_restrict_mem hd.measurableSet] with z he hz
    exact ⟨he,fun g => hm.dir g hz⟩
  refine ⟨density, fun {l} h => ?_⟩
  simp only [vol_patch]
  have den i := density i isOpen_interior interior_subset
    ((h.continuous i).mono interior_subset) ((h.eq i).mono interior_subset)
  refine ⟨den, fun M g => ?_⟩
  have T i : B.total (branchFace f l i) patch = B.total (branchFace f ℓ i) patch := by
    rw [Form.total, Form.total, vol_patch]
    exact integral_congr_ae ((den i).mono fun z h => h.1)
  have E i : energy (g i) (branchFace f l i) patch = energy (g i) (branchFace f ℓ i) patch := by
    rw [energy, energy, vol_patch]
    exact integral_congr_ae ((den i).mono fun z h => h.2 _)
  simp [signed, Form.meshJ, Form.faceJ, charge, T, E]

end

theorem Pool.of_prerequisites [CuspComparison.{u}] [Scale.{u,u}] : Pool.{u} where
  flows := CoverCosts.flows

/-! ## Reflection -/

theorem stamped [Tablet.{u}]
    {S U : Type} [TopologicalSpace U] {q : U → S}
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
    {ρ : deck q →* (X ≃ᵢ X)}
    (hw : ∀ γ, WMap (ρ γ)) (hfin : Finite ρ.range) :
    ∃ B : Form X, B.Valid ∧ ∀ γ, B.MapsTo B (ρ γ) := by
  obtain ⟨A,h⟩ := (Tablet.wax X).get
  obtain ⟨v,p⟩ := (Tablet.wax X).average h ρ.range (by rintro ⟨-,γ,rfl⟩; exact hw γ)
  exact ⟨_,v,fun γ => p ⟨_,γ,rfl⟩⟩

theorem CoverIndependence.of_prerequisites
    [Tablet.{u}] [SignedPieces.{u}] [Principle.{u}] [Bounty.{u}] [Hoist] [WeakCalculus.EdgeCharts] :
    CoverIndependence.{u} where
  invariant := stamped
  reflection := by
    intro S _ _ U _ q ι _ X _ _ _ _ _ _ _ M p ℓ ρ f L hc hp hq hl hw hfin hf hlip
    have mk {M g j} (hj : Minted M g p ρ f j)
        {B : Form X} (hb : B.Valid) (hi : ∀ γ, B.MapsTo B (ρ γ)) :
        Marks j (charge g (branchFace f ℓ)) (signed B M (branchFace f ℓ)) := by
      obtain ⟨_,_,_,_,_,hp,hm,rfl⟩ := hj
      obtain ⟨-, fin, e⟩ := (Bounty.law hm).mesh hf hp hl hlip hb hi
      exact ⟨fin, e.trans (((SignedPieces.wraps X).piece hb M hlip).2.2 g)⟩
    obtain ⟨B,hb,hi⟩ := stamped hw hfin
    refine ⟨⟨hc,hp.rev⟩, ?_, ?_, mk, ?_⟩
    · intro g hg
      obtain ⟨_,_,hp'⟩ := WeakCalculus.EdgeCharts.realize hp hc hg
      obtain ⟨_,_,hol⟩ := Hoist.surface_cover_reg hq
      exact ⟨_,_,_,inferInstance,inferInstance,hp.compact,hp',⟨hq,hol,hw,hfin⟩,rfl⟩
    · intro g j j' h h'
      have m := mk h hb hi
      have n := mk h' hb hi
      exact (ENNReal.toReal_eq_toReal_iff' m.finite n.finite).mp (by rw [m.identity,n.identity])
    · intro N g h j k _ hj hk
      have m := mk hj hb hi
      have n := mk hk hb hi
      refine mirror_of m.finite n.finite (fun e => ?_) (fun e => ?_)
      · rw [m.identity,n.identity,e, ((SignedPieces.wraps X).piece hb M hlip).2.1]
        ring
      · rw [m.identity,n.identity,e]
        ring
  upstairs := by
    intro _ _ X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ g _ p _ _ _ F _ hp hq hf hF hG d hd
    refine ⟨mirror_div (Principle.law hp hq hf hF hG) d hd, fun B hb => Marks.div ?_ d hd⟩
    have hlip := hf.congr (fun i => (hF i).symm)
    have wax := Tablet.wax X
    rw [← wax.mesh hb hp F hlip]
    refine ⟨ENNReal.ofReal_ne_top, ?_⟩
    rw [ENNReal.toReal_ofReal ((wax.faces hb.toLocal).range M hp.smooth hlip).1]
    exact ((SignedPieces.wraps X).piece hb M hlip).2.2 g
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
