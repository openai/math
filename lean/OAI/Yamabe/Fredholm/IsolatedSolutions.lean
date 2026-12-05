module

public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence

namespace OAI

/-!
# Smooth interface for the degree on closed manifolds

* `IsOpenGaugeCondition`: restrict to an open subgroup of the gauge group.
* `IsolatedLocus q B S W`: a compact, open, free portion of smooth solutions modulo smooth
  gauges. `IsolatedFamily` for families.

No Sobolev spaces needed as input. For degree, see `OAI.Yamabe.Fredholm.MonopoleCount`.
-/

set_option autoImplicit false

@[expose] public section
open Filter Set Topology
open scoped Yamabe.NormedInstances
namespace Yamabe.Fredholm
open Manifolds Monopole

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A cut on the gauge group (e.g. vanishing of a winding). -/
abbrev GaugeCondition (X : Type) := Set (X → SpinGaugeGroup)

/-- A cut defines an open subgroup of continuous gauges. Continuity measured in frames;
the uniform bound is measured without changing frames (group of fibers is compact). -/
structure IsOpenGaugeCondition (B : Bundle X SpinGaugeGroup) (S : GaugeCondition X) : Prop where
  one : 1 ∈ S
  mul : ∀ ⦃g h⦄, B.Gauge B 0 g → B.Gauge B 0 h → g ∈ S → h ∈ S → g * h ∈ S
  inv : ∀ ⦃g⦄, B.Gauge B 0 g → g ∈ S → g⁻¹ ∈ S
  nhds : ∃ U ∈ 𝓝 (1 : SpinGaugeGroup), ∀ ⦃g⦄, B.Gauge B 0 g → (∀ x, g x ∈ U) → g ∈ S

/-- Smooth solution. -/
def SolutionSet (q : Equation X) (B : Bundle X SpinGaugeGroup) (c : Configuration X) : Prop :=
  B.SmoothConfig ⊤ c ∧ q.operator B c = 0

/-- Invariance under smooth cut gauges. Only the values of `W` on solutions matter. -/
def Stable (q : Equation X) (B : Bundle X SpinGaugeGroup) (S : GaugeCondition X)
    (W : Configuration X → Prop) : Prop :=
  ∀ ⦃c g⦄, SolutionSet q B c → W c → B.Gauge B ⊤ g → g ∈ S →
    SolutionSet q B (B.act B g c) → W (B.act B g c)

/-- An isolated solution set as data for degree in families. Assumptions on `X`, `B`, `q`, `S` separate.
The tests for compactness and isolation use ultrafilters on sequences; in applications
the parameter will be first countable. -/
structure IsolatedFamily {T : Type} [TopologicalSpace T]
    (q : T → Equation X) (s : Set T) (B : Bundle X SpinGaugeGroup) (S : GaugeCondition X)
    (W : T → Configuration X → Prop) : Prop where
  invariant : ∀ ⦃t⦄, t ∈ s → Stable (q t) B S (W t)
  free : ∀ ⦃t c g⦄, t ∈ s → SolutionSet (q t) B c → W t c → B.Gauge B ⊤ g → g ∈ S →
    B.act B g c = c → g = 1
  compact (U : Ultrafilter ℕ) {t : ℕ → T} {t' : T} {c : ℕ → Configuration X} :
    t' ∈ s → Tendsto t U (𝓝 t') →
    (∀ᶠ n in (U : Filter ℕ), t n ∈ s ∧ SolutionSet (q (t n)) B (c n) ∧ W (t n) (c n)) →
    ∃ (c' : Configuration X) (g : ℕ → X → SpinGaugeGroup), SolutionSet (q t') B c' ∧ W t' c' ∧
      (∀ᶠ n in (U : Filter ℕ), B.Gauge B ⊤ (g n) ∧ g n ∈ S) ∧
      B.ConfigConverges U ⊤ (fun n => B.act B (g n) (c n)) c'
  isolated (U : Ultrafilter ℕ) {t : ℕ → T} {t' : T} {c : ℕ → Configuration X} {c' : Configuration X} :
    t' ∈ s → Tendsto t U (𝓝 t') →
    (∀ᶠ n in (U : Filter ℕ), t n ∈ s ∧ SolutionSet (q (t n)) B (c n)) →
    SolutionSet (q t') B c' → W t' c' → B.ConfigConverges U ⊤ c c' →
    ∀ᶠ n in (U : Filter ℕ), W (t n) (c n)

/-- An isolated solution set at a single equation. -/
abbrev IsolatedLocus (q : Equation X) (B : Bundle X SpinGaugeGroup) (S : GaugeCondition X)
    (W : Configuration X → Prop) : Prop :=
  IsolatedFamily (fun _ : Unit => q) univ B S (fun _ => W)

/-! ### Basic lemmas -/

variable {B : Bundle X SpinGaugeGroup} {S S' : GaugeCondition X}

theorem IsOpenGaugeCondition.univ (B : Bundle X SpinGaugeGroup) :
    IsOpenGaugeCondition B Set.univ where
  one := mem_univ _
  mul := by intros; exact mem_univ _
  inv := by intros; exact mem_univ _
  nhds := ⟨Set.univ, univ_mem, by intros; exact mem_univ _⟩

namespace IsolatedFamily

variable {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
  {q : T → Equation X} {s : Set T} {W W' : T → Configuration X → Prop}

/-- Reparametrization. -/
theorem comp (h : IsolatedFamily q s B S W)
    {s' : Set T'} {f : T' → T} (hc : Continuous f) (hf : MapsTo f s' s) :
    IsolatedFamily (fun t => q (f t)) s' B S (fun t => W (f t)) where
  invariant _ ht := h.invariant (hf ht)
  free _ _ _ ht := h.free (hf ht)
  compact U _ _ _ ht' ht hx :=
    h.compact U (hf ht') ((hc.tendsto _).comp ht) (hx.mono fun _ hn => ⟨hf hn.1, hn.2⟩)
  isolated U _ _ _ _ ht' ht hx :=
    h.isolated U (hf ht') ((hc.tendsto _).comp ht) (hx.mono fun _ hn => ⟨hf hn.1, hn.2⟩)

theorem mono (h : IsolatedFamily q s B S W) {s' : Set T} (hs : s' ⊆ s) :
    IsolatedFamily q s' B S W :=
  h.comp continuous_id hs

theorem isolatedLocus (h : IsolatedFamily q s B S W) {t : T} (ht : t ∈ s) :
    IsolatedLocus (q t) B S (W t) :=
  h.comp continuous_const (fun _ _ => ht)

/-- Change the cut and the predicate on irrelevant inputs. -/
theorem congr (h : IsolatedFamily q s B S W)
    (hS : ∀ g, B.Gauge B ⊤ g → (g ∈ S ↔ g ∈ S'))
    (hW : ∀ t ∈ s, ∀ c, SolutionSet (q t) B c → (W t c ↔ W' t c)) :
    IsolatedFamily q s B S' W' where
  invariant _ ht _ _ hc hw hg hm ha := (hW _ ht _ ha).mp
    (h.invariant ht hc ((hW _ ht _ hc).mpr hw) hg ((hS _ hg).mpr hm) ha)
  free _ _ _ ht hc hw hg hm :=
    h.free ht hc ((hW _ ht _ hc).mpr hw) hg ((hS _ hg).mpr hm)
  compact U t t' c ht' ht hc := by
    obtain ⟨c', g, ha, hw, hg, hl⟩ :=
      h.compact U (c := c) ht' ht (hc.mono fun _ hn =>
        ⟨hn.1, hn.2.1, (hW _ hn.1 _ hn.2.1).mpr hn.2.2⟩)
    exact ⟨c', g, ha, (hW _ ht' _ ha).mp hw,
      hg.mono fun _ hn => ⟨hn.1, (hS _ hn.1).mp hn.2⟩, hl⟩
  isolated U _ _ _ _ ht' ht hc ha hw hl := by
    filter_upwards [hc, h.isolated U ht' ht hc ha ((hW _ ht' _ ha).mpr hw) hl]
    exact fun _ hn => (hW _ hn.1 _ hn.2).mp

theorem empty (he : ∀ t ∈ s, ∀ c, SolutionSet (q t) B c → ¬ W t c) :
    IsolatedFamily q s B S W where
  invariant _ ht _ _ hc hw := (he _ ht _ hc hw).elim
  free _ _ _ ht hc hw := (he _ ht _ hc hw).elim
  compact _ _ _ _ _ _ hc := by
    obtain ⟨n, ht, ha, hw⟩ := hc.exists
    exact (he _ ht _ ha hw).elim
  isolated _ _ _ _ _ ht _ _ hc hw := (he _ ht _ hc hw).elim

end IsolatedFamily

namespace IsolatedLocus

variable {q : Equation X} {W W' : Configuration X → Prop}

theorem stable (h : IsolatedLocus q B S W) : Stable q B S W :=
  h.invariant (mem_univ ())

theorem isFree (h : IsolatedLocus q B S W) :
    ∀ ⦃c g⦄, SolutionSet q B c → W c → B.Gauge B ⊤ g → g ∈ S →
    B.act B g c = c → g = 1 :=
  fun _ _ => h.free (mem_univ ())

theorem congr (h : IsolatedLocus q B S W)
    (hS : ∀ g, B.Gauge B ⊤ g → (g ∈ S ↔ g ∈ S'))
    (hW : ∀ c, SolutionSet q B c → (W c ↔ W' c)) :
    IsolatedLocus q B S' W' :=
  IsolatedFamily.congr h hS fun _ _ => hW

theorem empty (he : ∀ c, SolutionSet q B c → ¬ W c) : IsolatedLocus q B S W :=
  IsolatedFamily.empty fun _ _ => he

end IsolatedLocus

end Yamabe.Fredholm

end

end OAI
