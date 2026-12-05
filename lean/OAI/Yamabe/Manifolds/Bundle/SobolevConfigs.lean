module

public import OAI.Yamabe.Gauge.Configuration
public import OAI.Yamabe.Manifolds.Bundle.MixedConfigs
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Manifolds.Bundle.ConfigFamilies
import OAI.Yamabe.Manifolds.Bundle.SobolevConnections
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence

namespace OAI

/-!
# Sobolev configuration calculus

The local predicate on families, MixedConfigWithin, is accessible entirely through
connection and vector bundle APIs. In particular one can replace it by MixedSectionWithin
of the configuration difference from a fixed sufficiently smooth reference
field. This applies to our smooth default connection capped with zero spinor,
so on compact base we get the local/global criterion: a smooth family of
Sobolev configurations is the same as a family that is locally mixed around
each spatial point. See `sw_iff_xMixW`.

Ordinary joint smoothness implies mixed regularity, so we can smoothly load
any jointly smooth family into the Sobolev setting. Conversely the identity
family of Sobolev configurations is locally mixed, hence jointly smooth up
to (Sobolev order − 3).
-/

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Manifolds Sobolev Monopole Gauge
open Set Filter Topology

sobModels X E
variable
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {B : Bundle X SpinGaugeGroup} {n : ℕ∞} {m : ℕ} [HighOrder m]
  {c c' : Z → Configuration X} {c₀ : Configuration X}
  {s : Set Z} {z : Z} {x : X}

namespace Manifolds.Bundle

theorem ConfigFamilyAt.mixedConfig (h : B.ConfigFamilyAt ⊤ c z x) :
    B.MixedConfig n m c z x :=
  ⟨h.A.mixedConnection, MixedSection.of_joint (h.v.of_le le_top)⟩

omit [HighOrder m] in
theorem MixedConfig.configFamilyAt (h : B.MixedConfig n m c z x)
    (k : ℕ) (hkn : (k : ℕ∞) ≤ n) (hkm : k + 3 ≤ m) :
    B.ConfigFamilyAt k c z x :=
  ⟨MixedConnection.connectionFamilyAt h.1 k hkn hkm, MixedSection.joint h.2 hkn hkm⟩

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [HighOrder m] in
theorem MixedConfigWithin.of_le {n' : ℕ∞} {m' : ℕ} [HighOrder m']
    (h : B.MixedConfigWithin n m c s z x) (hn : n' ≤ n) (hm : m' ≤ m) :
    B.MixedConfigWithin n' m' c s z x :=
  ⟨h.1.of_le hn hm, (h.2.of_le hn).lower hm⟩

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [HighOrder m] in
theorem MixedConfigWithin.mono {s' : Set Z} (h : B.MixedConfigWithin n m c s z x) (hs : s' ⊆ s) :
    B.MixedConfigWithin n m c s' z x :=
  ⟨h.1.mono hs, h.2.mono hs⟩

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [HighOrder m] in
theorem MixedConfigWithin.congr (h : B.MixedConfigWithin n m c s z x)
    (he : ∀ᶠ p in 𝓝[insert z s ×ˢ univ] (z, x), c' p.1 p.2 = c p.1 p.2) :
    B.MixedConfigWithin n m c' s z x :=
  ⟨h.1.congr (he.mono fun _ hp => congrArg Prod.fst hp),
    h.2.congr (he.mono fun _ hp => congrArg Prod.snd hp)⟩

theorem MixedConfigWithin.eventually (h : B.MixedConfigWithin n m c s z x) (hB : B.RegularAt ⊤ x) :
    ∀ᶠ p in 𝓝[insert z s ×ˢ univ] (z, x), B.MixedConfigWithin n m c s p.1 p.2 := by
  filter_upwards [h.1.eventually hB.adjointGaugeBundle, h.2.eventually (hB.positiveSpinors.of_le le_top)] with p ha hv
  exact ⟨ha, hv⟩

omit [HighOrder m] [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem MixedConfigWithin.reparam {T : Type} [TopologicalSpace T] [Space T]
    {f : T → Z} {u : Set T} {t : T}
    (h : B.MixedConfigWithin n m c s (f t) x) (hf : SmoothWithin n f u t) (hm : MapsTo f u s) :
    B.MixedConfigWithin n m (fun v => c (f v)) u t x :=
  ⟨h.1.reparam hf hm, h.2.reparamW hf (mem_of_superset self_mem_nhdsWithin hm)⟩

omit [HighOrder m] [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem MixedConfig.reparam {T : Type} [TopologicalSpace T] [Space T]
    {f : T → Z} {t : T}
    (h : B.MixedConfig n m c (f t) x) (hf : SmoothAt n f t) :
    B.MixedConfig n m (fun v => c (f v)) t x :=
  MixedConfigWithin.reparam h hf (mapsTo_univ _ _)

theorem MixedConfigWithin.smoothConfigAt (h : B.MixedConfigWithin n m c s z x) :
    B.SmoothConfigAt 2 (c z) x :=
  ⟨h.1.smoothConnectionAt, by simpa using h.2.right (r := 2) (by have := high_order m; omega)⟩

omit [DimensionLEFour E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X
    ⊤] in
theorem MixedConfigWithin.slice (h : B.MixedConfigWithin n m c s z x) :
    B.MixedConfig ⊤ m (fun _ : ℝ => c z) 0 x :=
  ⟨h.1.slice, h.2.slice⟩

theorem MixedConfigWithin.sub (h : B.MixedConfigWithin n m c s z x)
    (h' : B.MixedConfigWithin n m c' s z x) :
    B.configDifferences.MixedSectionWithin n m (fun w => c w - c' w) s z x :=
  (h.1.sub h'.1).prodMk (h.2.sub h'.2)

theorem MixedConfigWithin.add (h : B.MixedConfigWithin n m c s z x)
    (h' : B.configDifferences.MixedSectionWithin n m c' s z x) :
    B.MixedConfigWithin n m (fun w => c w + c' w) s z x :=
  ⟨h.1.add h'.fst, h.2.add h'.snd⟩

end Manifolds.Bundle

namespace Gauge

variable [Fact (B.Regular ⊤)]

omit [DimensionLEFour E] in
theorem xSm_referenceConfig (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] :
    B.SmoothConfig ⊤ (referenceConfig B) := by
  have hB : B.Regular ⊤ := Fact.out
  exact fun x => ⟨hB.adjointGaugeBundle.smoothConnection_defaultConn x, Bundle.smoothSectionAt_zero⟩

omit [Fact (B.Regular ⊤)] in
private theorem smoothConfig_const {a : Configuration X} (h : B.SmoothConfig ⊤ a) :
    B.MixedConfigWithin n m (fun _ => a) s z x := by
  have hA : B.adjointGaugeBundle.SmoothConnection ⊤ a.A := fun y => (h y).1
  exact ⟨(hA.cSob (m := m)).mixedConnectionWithin, Bundle.MixedSectionWithin.space ((h x).v.of_le le_top)⟩

theorem xMixW_iff_vMixW :
    B.MixedConfigWithin n m c s z x ↔
    B.configDifferences.MixedSectionWithin n m (fun w => configDifference B (c w)) s z x := by
  simp_rw [configDifference_eq]
  have href : B.MixedConfigWithin n m (fun _ => referenceConfig B) s z x :=
    smoothConfig_const (xSm_referenceConfig B)
  exact ⟨fun h => h.sub href, fun h => by simpa using href.add h⟩

variable [CompactSpace X]

theorem sobolevConfig_iff :
    SobolevConfig B m c₀ ↔ ∀ x, B.MixedConfig ⊤ m (fun _ : ℝ => c₀) 0 x := by
  have hB : B.Regular ⊤ := Fact.out
  simp_rw [Bundle.MixedConfig, xMixW_iff_vMixW]
  exact Bundle.sob_iff hB.configDifferences

theorem sobolevConfig_iff_parts :
    SobolevConfig B m c₀ ↔ B.adjointGaugeBundle.SobolevConnection m c₀.A ∧ B.positiveSpinors.SobolevSection m c₀.v := by
  have hB : B.Regular ⊤ := Fact.out
  rw [sobolevConfig_iff, Bundle.sob_iff hB.positiveSpinors]
  exact forall_and

theorem sobolevConfig_of_xSm (h : B.SmoothConfig ⊤ c₀) : SobolevConfig B m c₀ :=
  sobolevConfig_iff.mpr (fun _ => smoothConfig_const h)

theorem SobolevConfig.xMixW (h : SobolevConfig B m c₀) :
    B.MixedConfigWithin n m (fun _ => c₀) s z x := by
  have ha := sobolevConfig_iff.mp h x
  exact Bundle.MixedConfigWithin.reparam (c := fun _ : ℝ => c₀) (f := fun _ => (0:ℝ))
    (Bundle.MixedConfigWithin.of_le ha le_top le_rfl)
    smoothWithin_const (mapsTo_univ _ _)

theorem SobolevConfig.xSm_of_le (h : SobolevConfig B m c₀) (k : ℕ) (hk : k + 3 ≤ m) :
    B.SmoothConfig k c₀ :=
  fun x => by
    have hx := sobolevConfig_iff.mp h x
    exact ⟨Bundle.MixedSectionWithin.right hx.1 hk, hx.2.right hk⟩

theorem SobolevConfig.xSm (h : SobolevConfig B m c₀) :
    B.SmoothConfig 2 c₀ :=
  fun x => Bundle.MixedConfigWithin.smoothConfigAt (c := fun _ : ℝ => c₀) (sobolevConfig_iff.mp h x)

theorem xSm_cfg (a : ConfigurationSpace B m) :
    B.SmoothConfig 2 (configuration a) :=
  (sobolevConfig_config a).xSm

theorem SobolevConfig.of_le {k : ℕ} [HighOrder k] (h : SobolevConfig B m c₀) (hk : k ≤ m) :
    SobolevConfig B k c₀ :=
  sobolevConfig_iff.mpr fun x => Bundle.MixedConfigWithin.of_le (sobolevConfig_iff.mp h x) le_rfl hk

theorem cfg_lower {k : ℕ} [HighOrder k] (hk : k ≤ m) (a : ConfigurationSpace B m) :
    configuration (B.configDifferences.lower m k a) = configuration a := by
  have hB : B.Regular ⊤ := Fact.out
  rw [config_eq, config_eq, Bundle.lower_val hB.configDifferences hk]

theorem xMixW_iff :
    (∀ x, B.MixedConfigWithin n m c s z x) ↔
    (∀ᶠ w in 𝓝[insert z s] z, SobolevConfig B m (c w)) ∧
      SmoothWithin n (fun w => toConfigurationSpace B m (c w)) s z := by
  have hB : B.Regular ⊤ := Fact.out
  simp_rw [xMixW_iff_vMixW]
  exact Bundle.mixedSectionWithin_iff hB.configDifferences

theorem xMix_iff :
    (∀ x, B.MixedConfig n m c z x) ↔
    (∀ᶠ w in 𝓝 z, SobolevConfig B m (c w)) ∧
      SmoothAt n (fun w => toConfigurationSpace B m (c w)) z := by
  unfold Bundle.MixedConfig
  rw [xMixW_iff, insert_eq_of_mem (mem_univ z), nhdsWithin_univ]
  rfl

theorem sw_iff_xMixW {f : Z → ConfigurationSpace B m} :
    SmoothWithin n f s z ↔ ∀ x, B.MixedConfigWithin n m (fun w => configuration (f w)) s z x := by
  have hB : B.Regular ⊤ := Fact.out
  simp_rw [xMixW_iff_vMixW, configDifference_config]
  exact Bundle.smoothWithin_iff_mixedSectionWithin hB.configDifferences

theorem sa_iff_xMix {f : Z → ConfigurationSpace B m} :
    SmoothAt n f z ↔ ∀ x, B.MixedConfig n m (fun w => configuration (f w)) z x :=
  sw_iff_xMixW

theorem sa_toConfigurationSpace (h : ∀ x, B.ConfigFamilyAt ⊤ c z x) :
    SmoothAt ⊤ (fun w => toConfigurationSpace B m (c w)) z :=
  (xMix_iff.mp fun x => (h x).mixedConfig).2

theorem xMix_cfg (a : ConfigurationSpace B m) (x : X) :
    B.MixedConfig ⊤ m configuration a x :=
  (sa_iff_xMix (f := id)).mp smoothAt_id x

end Gauge
end Yamabe

end
end OAI

namespace OAI

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Manifolds Sobolev Monopole Gauge
open Set Filter Topology

sobModels X E
variable
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {B : Bundle X SpinGaugeGroup} {n : ℕ∞} {m : ℕ} [HighOrder m]
  {c c' : Z → Configuration X} {c₀ : Configuration X}
  {s : Set Z} {z : Z} {x : X}

namespace Manifolds.Bundle

end Manifolds.Bundle

namespace Gauge

variable [Fact (B.Regular ⊤)]

variable [CompactSpace X]

end Gauge
end Yamabe

end

end OAI
