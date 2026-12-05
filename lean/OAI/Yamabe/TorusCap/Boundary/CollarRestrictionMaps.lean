module

public import OAI.Yamabe.TorusCap.Boundary.CollarRestrictionCut
import OAI.Yamabe.TorusCap.Boundary.CollarPacked
import OAI.Yamabe.Gauge.Restriction
import OAI.Yamabe.Gauge.ConfigurationAction
import OAI.Yamabe.Gauge.EquationRestriction
import OAI.Yamabe.Manifolds.Riemannian.Regularity

namespace OAI

/-!
# Gluing configurations

For linear fields, pack both on X and on the halves using the solder.
Packing commutes with restriction since the solder itself restricts.
This reduces gluing to the analogous lemma for sections of an associated
bundle to the structure group.

Then the affine gluing criterion follows by subtracting the restrictions
of a global reference.
-/

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Collar
open RestrictionCalculus
open Manifolds Sobolev OAI.Yamabe.Boundary Monopole Gauge

namespace GluingCompatible

section

venues X EX
include EX
variable [CompactSpace X] [DimensionLEFour EX]
venues Y EY
include EY
variable [CompactSpace Y] [DimensionLEFour EY]
variable {t : Tube X Tor3} {P : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X} [Fact (P.bundle.Regular ⊤)]
variable {s : Tube Y Tor3} {B : FramedBundle Y Tor3 SpinGaugeGroup} {r : Equation Y} [Fact (B.bundle.Regular ⊤)]
variable {k : Restriction P.bundle B.bundle} {m : ℕ} [HighOrder m]

-- Restriction compatibility. No relation between collars needed here.
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
private theorem ClIn_pull (h : CollarCompatible t P q) (h' : CollarCompatible s B r)
    (hk : k.Regular) (he : k.Fits q r) (x : ConfigurationSpace B.bundle m) (p : X) :
    sobolevDomainIdentification P.bundle q.solderForm m ((k.pullbackConfig m).contLinear x) p =
      fullSymbol.ρ (k.u p) (sobolevDomainIdentification B.bundle r.solderForm m x (k.f p)) := by
  have heq (u) : q.solderForm p u = SpinGaugeGroup.rotRep (k.u p) (r.solderForm (k.f p) (diff k.f p u)) := by
    unfold Restriction.Fits at he
    rw [he]; rfl
  have hi := (solder_ready h p).isInvertible
  have hj := (solder_ready h' (k.f p)).isInvertible
  rw [sobolevDomainIdentification_apply h.bundle.regular_bundle (solder_ready h), sobolevDomainIdentification_apply h'.bundle.regular_bundle (solder_ready h'),
    hk.contLinear_pullbackConfig_val]
  refine Prod.ext (ContinuousLinearMap.ext fun z => ?_) rfl
  let a := SpinGaugeGroup.adGauge (k.u p)
  let w := SpinGaugeGroup.rotRep (k.u p)
  let v := (q.solderForm p).inverse z
  change a ((x (k.f p)).1 (diff k.f p v)) =
    a ((x (k.f p)).1 ((r.solderForm (k.f p)).inverse (w.symm z)))
  symm
  congr 2
  rw [hj.inverse_apply_eq, w.symm_apply_eq]
  exact (hi.self_apply_inverse z).symm.trans (heq _)

end

venues X EX
include EX
variable [CompactSpace X] [DimensionLEFour EX]
venues L EL
include EL
variable [CompactSpace L] [DimensionLEFour EL]
venues R ER
include ER
variable [CompactSpace R] [DimensionLEFour ER]

variable {g : Glue L R X Tor3} {b : BundleGluing L R X Tor3 SpinGaugeGroup} {q : Equation X} {m : ℕ} [HighOrder m]
variable [Fact (b.left.bundle.Regular ⊤)] [Fact (b.right.bundle.Regular ⊤)] [Fact (b.whole.bundle.Regular ⊤)]

variable (h : GluingCompatible g b q)
include h

section

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R]
    [BorelSpace R]

private theorem pack_variationSplitting (x : ConfigurationSpace b.whole.bundle m) :
    Prod.map (sobolevDomainIdentification b.left.bundle (leftEq g b.rotationBundle q).solderForm m)
      (sobolevDomainIdentification b.right.bundle (rightEq g b.rotationBundle q).solderForm m) (variationSplitting g b m x) =
    (b.push fullSymbol.ρ).splitSobolev g m (sobolevDomainIdentification b.whole.bundle q.solderForm m x) := by
  have hb := h.bundle.push fullSymbol.ρ
  refine Prod.ext (HilbertSections.val_injective ?_) (HilbertSections.val_injective ?_)
  · refine Eq.trans ?_ (BundleGluing.splitSobolev_fst h.glue hb (sobolevDomainIdentification b.whole.bundle q.solderForm m x)).symm
    exact funext (ClIn_pull h.left h.whole (ok_leftRestriction h.glue h.bundle) (fits_leftRestriction g b q) x)
  · refine Eq.trans ?_ (BundleGluing.splitSobolev_snd h.glue hb (sobolevDomainIdentification b.whole.bundle q.solderForm m x)).symm
    exact funext (ClIn_pull h.right h.whole (ok_rightRestriction h.glue h.bundle) (fits_rightRestriction g b q) x)

theorem variationSplitting_injective : Function.Injective (variationSplitting g b m) := by
  intro x y e
  apply (bijective_sobolevDomainIdentification h.whole.bundle.regular_bundle (solder_ready h.whole)).injective
  apply BundleGluing.splitSobolev_injective h.glue (h.bundle.push fullSymbol.ρ)
  exact (pack_variationSplitting h x).symm.trans ((congrArg _ e).trans (pack_variationSplitting h y))

theorem mem_range_variationSplitting_iff
    (x : ConfigurationSpace b.left.bundle m × ConfigurationSpace b.right.bundle m) :
    x ∈ Set.range (variationSplitting g b m) ↔
      ∀ i < m, variationJets g.leftTube b.left m i x.1 = variationJets g.rightTube b.right m i x.2 := by
  let f := Prod.map (sobolevDomainIdentification b.left.bundle (leftEq g b.rotationBundle q).solderForm m)
    (sobolevDomainIdentification b.right.bundle (rightEq g b.rotationBundle q).solderForm m)
  let P := b.push fullSymbol.ρ
  have main : x ∈ Set.range (variationSplitting g b m) ↔ f x ∈ (P.splitSobolev g m).range := by
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, (pack_variationSplitting h y).symm⟩
    · rintro ⟨z, e⟩
      obtain ⟨y, rfl⟩ := (bijective_sobolevDomainIdentification h.whole.bundle.regular_bundle (solder_ready h.whole)).surjective z
      have he := (pack_variationSplitting h y).trans e
      refine ⟨y, Prod.ext ?_ ?_⟩
      · exact (bijective_sobolevDomainIdentification h.left.bundle.regular_bundle (solder_ready h.left)).injective
          (congrArg Prod.fst he)
      · exact (bijective_sobolevDomainIdentification h.right.bundle.regular_bundle (solder_ready h.right)).injective
          (congrArg Prod.snd he)
  refine (main.trans (BundleGluing.mem_range_splitSobolev_iff h.glue
    (h.bundle.push fullSymbol.ρ) _)).trans ?_
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [variationJets_eq h.left hi, variationJets_eq h.right hi, (Bochner.configurationTrace _).injective.eq_iff]
  rfl

theorem configurationSplitting_injective : Function.Injective (configurationSplitting g b m) := by
  intro x y e
  apply sub_eq_zero.mp
  apply variationSplitting_injective h
  rw [map_zero]
  change (configurationSplitting g b m).contLinear (x -ᵥ y) = _
  rw [ContinuousAffineMap.contLinear_map_vsub, e, vsub_self]

theorem mem_range_configurationSplitting_iff
    (x : ConfigurationSpace b.left.bundle m × ConfigurationSpace b.right.bundle m) :
    x ∈ Set.range (configurationSplitting g b m) ↔
      ∀ i < m, configurationJets g.leftTube b.left m i x.1 = configurationJets g.rightTube b.right m i x.2 := by
  have forward (y : ConfigurationSpace b.whole.bundle m) (i) (hi : i < m) :
      configurationJets g.leftTube b.left m i (configurationSplitting g b m y).1 =
      configurationJets g.rightTube b.right m i (configurationSplitting g b m y).2 :=
    (configurationJets_left h hi y).trans (configurationJets_right h hi y).symm
  constructor
  · rintro ⟨y, rfl⟩
    exact forward y
  · intro hx
    let o := (0 : ConfigurationSpace b.whole.bundle m)
    let a := configurationSplitting g b m o
    have hx' : x -ᵥ a ∈ Set.range (variationSplitting g b m) := by
      refine (mem_range_variationSplitting_iff h _).mpr fun i hi => ?_
      change (configurationJets g.leftTube b.left m i).contLinear (x.1 -ᵥ a.1) =
        (configurationJets g.rightTube b.right m i).contLinear (x.2 -ᵥ a.2)
      rw [ContinuousAffineMap.contLinear_map_vsub,
          ContinuousAffineMap.contLinear_map_vsub, hx i hi, forward o i hi]
    obtain ⟨y, hy⟩ := hx'
    refine ⟨y +ᵥ o, ?_⟩
    rw [ContinuousAffineMap.map_vadd]
    change variationSplitting g b m y +ᵥ a = _
    rw [hy, vsub_vadd]

end

end GluingCompatible

end Yamabe.TorusCap.Boundary.Collar

end

end

end OAI
