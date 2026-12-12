module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.AffineSegments
public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Switch
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.GaugeExistence
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Frequency

/-!
# Closing the gauge

The cold qualification and geometry input on wires comes from
the ExteriorCost law. We identify the prices by an option-packed bin.
We collect the cold and warm statements into GaugeExistence.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open ExteriorCost ShiftedLattice PeriodRelations.Score Tensor Tensor.Flat

namespace OBin

section
variable (X : Type) [Fintype X] [Nonempty X] (a b : ℝ)

@[implicit_reducible] def bin :
    Bin (Tile.wire X a).gen.portLayout (Tile.wire X b).gen.portLayout where
  dst := (PortLayout.atom a (Option X)).prod (.atom b (Option X))
  inL x := (some x, none)
  inR x := (none, some x)
  injL _ _ h := Option.some.inj (congrArg Prod.fst h)
  injR _ _ h := Option.some.inj (congrArg Prod.snd h)
  localL _ _ _ h := ⟨fun k => congrArg some (h k), fun _ => rfl⟩
  localR _ _ _ h := ⟨fun _ => rfl, fun k => congrArg some (h k)⟩
  y := b
  tag i := i.2.isSome
  tagAt _ _ h := congrArg Option.isSome (h.2 rfl)
  tagL _ := rfl
  tagR _ := rfl

lemma rad : (bin X a b).dst.rad ≤ max |a| |b| :=
  (PortLayout.rad_prod_le ..).trans (max_le_max (PortLayout.rad_atom_le ..) (PortLayout.rad_atom_le ..))

lemma gen :
    ThermalPrice.vec ((bin X a b).gen (Tile.wire X a) (Tile.wire X b)).mat = switchTensor X := by
  classical
  funext ⟨x, i⟩
  let d := bin X a b
  change ((Tile.wire X a).gen.mat * probe d.inL + (Tile.wire X b).gen.mat * probe d.inR) x i = _
  erw [Gen.wire_mat, Matrix.one_mul, Matrix.one_mul, Matrix.add_apply,
    probe_apply, probe_apply, switchTensor]
  dsimp [d, bin]
  change Option X × Option X at i
  split
  · next hi =>
      have hn : ¬(none,some x) = i := fun h => by cases h.trans hi.symm
      erw [ite_eq_right hn, ite_eq_left (Or.inl hi.symm), add_zero]
  · next hi =>
      split
      · next hj => erw [ite_eq_left (Or.inr hj.symm), zero_add]
      · next hj => rw [ite_eq_right (fun h => h.elim (fun e => hi e.symm) (fun e => hj e.symm)), zero_add]

lemma layout (side : Side) (h : ℝ) :
    ((bin X a b).gen (Tile.wire X a) (Tile.wire X b)).portLayout.scene (side.hub h) X =
    switchLayout X side h a b := by
  change (Layout.atom _ _).prod (((PortLayout.atom a _).prod (.atom b _)).bank) = _
  rw [PortLayout.prod_bank, PortLayout.atom_bank, PortLayout.atom_bank]
  rfl

lemma score (r : ℝ) :
    (fun z => (bin X a b).score (Tile.wire X a) (Tile.wire X b) r z.2) =
    @switchScore X r := by
  funext z
  change (bif z.2.2.isSome then 0 + -r else 0) = _
  simp [switchScore]

theorem tower {v : Profile} (hv : v.Tight) (side : Side) (r : ℝ) :
    Tendsto (fun h => switchCost v X side h a b r - h * Real.log (Fintype.card X))
      atTop (𝓝 ((bin X a b).ice (Tile.wire X a) (Tile.wire X b) r v side)) := by
  refine (Gen.tendsto_coldVolume _ hv ((bin X a b).isScore _ _ r) side).congr (fun h => ?_)
  rw [switchCost, layout, gen, ← score X a b]
  rfl

end

end OBin

variable {ι : Type}

lemma tendsto_outer {f : ι × ℝ → ℝ} {l : Filter ι} {z : ℝ} {g : ι → ℝ}
    (h : Tendsto f (l.curry atTop) (𝓝 z))
    (hg : ∀ i, Tendsto (fun t => f (i,t)) atTop (𝓝 (g i))) :
    Tendsto g l (𝓝 z) := by
  intro s hs
  obtain ⟨t, ht, hc, hts⟩ := exists_mem_nhds_isClosed_subset hs
  have he : ∀ᶠ i in l, ∀ᶠ x in atTop, f (i,x) ∈ t := h.eventually ht
  exact he.mono fun i hi => hts (hc.mem_of_tendsto (hg i) hi)

namespace ColdLimit
variable {v : Profile} {s : Season ι}

def optionBoard (X : ThermalReg s.thermalScale) (a b : ℝ) :
    Board (Series.wire X a) (Series.wire X b) where
  bin i := OBin.bin (X i) (a * s.eps i) (b * s.eps i)
  rad := by
    refine (s.mild_const (max |a| |b|)).of_le (fun i => (div_le_iff₀ (s.eps_pos i)).mpr ?_)
    exact (OBin.rad ..).trans (by
      rw [abs_mul, abs_mul, abs_of_pos (s.eps_pos i), max_mul_of_nonneg _ _ (s.eps_pos i).le])

variable {X : ThermalReg s.thermalScale}
variable (g : ColdLimit v) (h : SwitchLimit)
include h

include g in
lemma option_lim (hX : X.Warm) (a b r : ℝ) :
    Tendsto ((optionBoard X a b).ice v r) s.U
      (𝓝 (gaussianCall ((b - a)*Real.sqrt X.rate) r)) := by
  apply tendsto_outer (f := fun p => switchCost v (X p.1) (s.side p.1) p.2
    (s.eps p.1 * a) (s.eps p.1 * b) r - p.2 * Real.log (Fintype.card (X p.1)))
  · have he := h (v := fun _ => v) (fun _ => g.tight) (fun _ => g.conic) X Side.east r
      (.of_forall s.eps_pos) s.eps_zero hX.hasRate
      (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := b))
    have hw := h (v := fun _ => v) (fun _ => g.tight) (fun _ => g.conic) X Side.west r
      (.of_forall s.eps_pos) s.eps_zero hX.hasRate
      (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := b))
    intro t ht
    refine ((he.eventually ht).and (hw.eventually ht)).mono (fun p k => ?_)
    dsimp
    cases s.side p.1
    · exact k.1
    · exact k.2
  · intro i
    dsimp
    rw [mul_comm _ a, mul_comm _ b]
    exact OBin.tower (X i) _ _ g.tight _ _

variable [Sound] [Frames]

lemma call_wire (hX : X.Warm) (a b r : ℝ) :
    call (g.pane (Figure.wire hX a)) (g.pane (Figure.wire hX b)) r =
      liftH (gaussianCall ((b - a)*Real.sqrt X.rate) r) :=
  ((optionBoard X a b).call_ice g
    ((Figure.wire hX a).uniform_zeroVolume g) ((Figure.wire hX b).uniform_zeroVolume g) r).trans
    ((g.tends_trim s).mpr (g.option_lim h hX a b r))

lemma thin_wire (hX : X.Warm) (a b : ℝ) :
    Thin (g.pane (Figure.wire hX a)) (g.pane (Figure.wire hX b)) :=
  ⟨_, integrableOn_gaussianCall _, fun _ _ => (g.call_wire h hX a b _).le⟩

lemma in_wires : InWires s g := by
  intro X hX a
  unfold InRoom
  rw [← Series.lat_wire_zero]
  exact ⟨g.thin_wire h hX 0 a, g.thin_wire h hX a 0⟩

open MeasureTheory

lemma wmetric (hc : (g.model s).OK) : WireMetric (g.model s) := by
  intro X hX a b
  have hw (a b r : ℝ) :
      call ((Figure.wire hX a).pt (g.model s)) ((Figure.wire hX b).pt (g.model s)) r =
      gaussianCall ((b-a)*Real.sqrt X.rate) r :=
    (HeightGroup.strictMono_liftH (H := RealGerm (g.model s).W.U)).injective
      ((Figure.lift_call _ hc _ _ _).trans (g.call_wire h hX a b r))
  rw [Priced.dist_sq]
  simp_rw [hw]
  rw [integral_add (integrableOn_gaussianCall _).integrable (integrableOn_gaussianCall _).integrable,
    integral_gaussianCall, integral_gaussianCall, mul_pow, mul_pow, Real.sq_sqrt hX.hasRate.nonneg]
  ring

end ColdLimit

/-- Assemble through the gauge input to width selection. -/
theorem GaugeExistence.of_estimates [HasInterchange] [MetricLaw] [Agreement] (h : ExteriorCost.SwitchLimit) :
    GaugeExistence := by
  intro _ _ _ v hv hc hs
  obtain ⟨μ,hμ⟩ := hs
  obtain ⟨snow⟩ := PeriodRelations.Score.ColdLimit.nonempty hv hμ
  let g : ColdLimit v := ⟨snow,hv,hc,paint hv hc⟩
  have hok {ι} (s : Season ι) : (g.model s).OK := g.ok (g.in_wires h)
  have hr {ι} (s : Season ι) : Ridge (g.model s) := by
    let := (hok s).basic _
    exact MetricLaw.cold (g.straight (hok s)) (g.wmetric h (hok s))
  exact ⟨⟨gaugeOfTwin hv hc (fun s => g.twin (hok s) (hr s))⟩,
    fun s a => g.warm_ok (hok s) a⟩
