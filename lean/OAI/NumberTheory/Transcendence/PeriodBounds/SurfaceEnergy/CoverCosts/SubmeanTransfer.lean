module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.FiniteSubmean
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.MeshTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.DiskScaling
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.IntegralBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.LipschitzFields
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus

/-!
# Submean and transfer

Get submean for ordinary maps with a triangulation. Uniform bound
via the signed integral estimate on closed surfaces. Also public
boundary formulation. Deduce glowing of finite monodromy fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal OAI.Analysis.Harmonic

open MeshCosts FieldRecovery
open scoped unitInterval

universe u

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
  {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S}
  [Buoy.{u}] [Tablet.{u}]

theorem costBound (hp : M.Realizes g p) (L : ℝ≥0) :
    ∃ C : ℝ, ∀ f : S → X, FaceLip L (fun i => f ∘ p i) → cost f ≤ ENNReal.ofReal C := by
  obtain ⟨C, h⟩ := Buoy.bound.{u} hp.smooth L
  obtain ⟨B, hb⟩ := (Tablet.wax X).get
  refine ⟨2 * C, fun f hl => ?_⟩
  rw [← (Tablet.wax X).mesh hb hp f hl]
  apply ENNReal.ofReal_le_ofReal
  exact (((Tablet.wax X).faces hb.toLocal).range M hp.smooth hl).2.trans
    (mul_le_mul_of_nonneg_left (h hl) (by norm_num))

variable [SurfaceCosts.{u}] [ExistenceOfSamples.{u}]

theorem boundary
    (hp : M.Realizes g p) {L : ℝ≥0}
    (F : S → C(Circle, X))
    (hl : ∀ z, FaceLip L (fun i => (fun x => F x z) ∘ p i)) :
    Integrable (fun z => (cost fun x => F x z).toReal) OAI.Analysis.Harmonic.circleMeasure ∧
      (cost fun x => wCenter (F x)).toReal ≤ ∫ z, (cost fun x => F x z).toReal ∂OAI.Analysis.Harmonic.circleMeasure := by
  obtain ⟨C, h⟩ := costBound (X := X) hp L
  have hF : Hold F := Buoy.hold hp (loopLip_iff.mpr hl)
  let flip : C(Circle × S, X) :=
    ⟨fun x => F x.2 x.1, by have := hF.continuous; fun_prop⟩
  have hm : Measurable (fun z => cost fun x => F x z) :=
    (ExistenceOfSamples.lsc.comp flip.curry.continuous).measurable
  have hf : ∫⁻ z, (cost fun x => F x z) ∂OAI.Analysis.Harmonic.circleMeasure ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal C) fun z => h _ (hl z))
    simp
  rw [integral_toReal hm.aemeasurable (Eventually.of_forall fun z =>
    (h _ (hl z)).trans_lt ENNReal.ofReal_lt_top)]
  exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,
    ENNReal.toReal_mono hf (SurfaceCosts.temper.mean F hF)⟩

private theorem two : TwoLaws (S := S) (X := X) cost where
  convex := hasConvexity_iff.mpr fun _ _ hf hg t =>
    ⟨Buoy.chordHold hf hg t, SurfaceCosts.temper.convex hf hg t⟩
  submean hp L := by
    obtain ⟨_, h⟩ := costBound (X := X) hp L
    exact hasSubmean_of_rings
      (fun f hl => ((h f hl).trans_lt ENNReal.ofReal_lt_top).ne)
      (fun F hl _ => boundary hp F hl)

end

theorem ClosedConvexity.of_prerequisites [Buoy.{u}] [Tablet.{u}] [SurfaceCosts.{u}] [ExistenceOfSamples.{u}] :
    ClosedConvexity.{u} where
  both := ⟨two, fun _ hd => two.div (by positivity)⟩

section

variable {ι U S : Type} [TopologicalSpace U] {q : U → S}
  {M : Mesh ι} {g : Cloth ι} {ℓ : ι → ℂ → U}
  {d : ℕ}
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
  {r : U → T} {M' : Mesh (ι × Fin d)} {t : ι × Fin d → ℂ → T}
  [Finite ι]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
  {B : Form X} {ρ : deck q →* (X ≃ᵢ X)}
  [Buoy.{u}] [Tablet.{u}] [SurfaceCosts.{u}] [ExistenceOfSamples.{u}] [Sealed.{u, u}]

theorem Tall.shines (h : Tall M g ℓ ρ.ker d r M' t)
    (hb : B.Valid) (hi : Braid B ρ) :
    Shines B ρ M g ℓ := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast h.pos
  -- Use common representative via a section.
  obtain ⟨s, hs⟩ := h.onto.hasRightInverse
  have eq {f : U → X} (hf : Equivariant ρ f) (x : U) : (f ∘ s) (r x) = f x := by
    obtain ⟨F, hF⟩ := h.descend le_rfl hf
    rw [Function.comp_apply, ← hF, hs, hF]
  have read {f : U → X} (hf : Equivariant ρ f) {L : ℝ≥0} (hl : FaceLip L (fun i => f ∘ ℓ i)) :
      cost (f ∘ s) ≠ ⊤ ∧
      (cost (f ∘ s)).toReal = d * shoot B M g ℓ f :=
    h.charge hf (eq hf) hl hb hi.form
  have hold {f : U → X} (hf : Equivariant ρ f) {L : ℝ≥0} (hl : FaceLip L (fun i => f ∘ ℓ i)) :
      Hold (f ∘ s) := Buoy.hold h.realizes (h.lip hf (eq hf) hl)
  constructor
  · intro f k L R hf hf' hk hk' u
    have cv := SurfaceCosts.temper.convex (hold hf hf') (hold hk hk') u
    obtain ⟨mf, ef⟩ := read hf hf'
    obtain ⟨mk, ek⟩ := read hk hk'
    have m₁ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 - (u : ℝ))) mf
    have m₂ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (u : ℝ))) mk
    have b := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨m₁, m₂⟩) cv
    rw [ENNReal.toReal_add m₁ m₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr u.2.2), ENNReal.toReal_ofReal u.2.1, ef, ek] at b
    apply le_of_mul_le_mul_left _ hd
    rw [← (read (chordEquivariant hf hk u) (chordLip hf' hk' u)).2]
    exact b.trans_eq (by ring)
  · intro F L hF hl
    have hL := loopLip_iff.mp hl
    obtain ⟨intg, le⟩ := boundary h.realizes (F ∘ s)
      (fun z => h.lip (hF z) (eq (hF z)) (hL z))
    have bill {f : U → X} (hf : Equivariant ρ f) {L : ℝ≥0} (hl : FaceLip L (fun i => f ∘ ℓ i)) :
        shoot B M g ℓ f = (cost (f ∘ s)).toReal / d := by
      rw [(read hf hl).2, mul_div_cancel_left₀ _ hd.ne']
    rw [bill (centerEquivariant hi.space hF) (centerLip hl)]
    simp_rw [fun z => bill (hF z) (hL z)]
    rw [integral_div]
    exact ⟨intg.div_const _, div_le_div_of_nonneg_right le hd.le⟩

end

theorem GateAmplification.of_prerequisites
    [Buoy.{u}] [Tablet.{u}] [SurfaceCosts.{u}] [ExistenceOfSamples.{u}] [Sealed.{u, u}] [Turret] :
    GateAmplification.{u} where
  glows hq := by
    intro X _ _ _ _ _ _ _ B ρ hfin hb hi
    have : ρ.ker.FiniteIndex := ⟨by rw [Subgroup.index_ker]; exact Nat.card_pos.ne'⟩
    intro ι _ M g p ℓ hc hg hp hl
    obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := Turret.choose hp hc hg hq hl ρ.ker
    exact h.shines hb hi

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
