module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TinyTheory.TinySpec
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.East
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Mobile
import OAI.NumberTheory.Langlands.WaveHeight
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Mixed slot estimate from upstream inputs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

open Diffusion

theorem mix [SlotsAPI] [TiltAPI] [KernelAPI] [SetupAPI]
    [HaveTapeDepth] [HaveTapeTransfer] [ModesTheory.{0}] [WaveTheory.{0}] [TinyTheory.{0}] :
    MixAPI where
  balanced h slots _ ok _ box _ _ :=
    Desk.balanced
      ⟨h.tape,h.label,h.separation,slots,ok,box⟩
  estimate := by
    intro R _ P L t G _ _ _ _ _ l m hp full one f ok i box w
    obtain ⟨p,hp'⟩ := (infinite_of_isSparse_compl hp.motion.sparse).nonempty
    have k := hp.jetSetup
    have wave := waveBounds hp.spectral_energy.spectrum.isLieWave
    have east : East l i f (Diffusion.cost m.retainedᶜ m.law) m.sample :=
      { tvalid := hp.tape
        valid := hp.label
        separation := hp.separation
        slots := (hp.slotSetup full).slots.ambient
        ok := ok
        box := box
        firm := hp.firm
        depth := hp.tape.depth
        validAt := ⟨p,_,hp.tape,hp.label,hp.subset hp',hp.localAt hp'⟩
        one := one
        setup := k
        interp := fun _ hu g => k.good.rk_ker hu g
        reg := by
          intro a ha
          apply (hp.energy_ne_top _).mp
          rw [hp.spectral_energy.eq_spectralEnergy a.signal.isSignal a.signal.nonneg]
          exact wave.smooth ha
        affine := fun ha => hp.affine.modeEnergy hp.spectral_energy _ _ ha }
    obtain ⟨s⟩ := wave.stairs f
    obtain ⟨c,H⟩ := east.ascent s w
    exact ⟨c,fun _ _ => east.estimate H⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
