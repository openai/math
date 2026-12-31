module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.CenteredMatch.Centered
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PacketEq
public import OAI.NumberTheory.Langlands.PiBoxBasic

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PacketRecover
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PacketOrbit
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Rigid
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Window

/-! Extending the equations from placements and recovering all solutions. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open Langlands

open _root_.Filter Langlands.SatakeEq Module

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K] {n : ℕ} {S : FinPlace F → Multiset ℂ}
  {X : FRep ℂ (ZF K ι)}

variable {R : FRep ℂ (Fin n → KF K ι)} {h : Times n → R}

/-- First-trace packet equation on Frobenius elements. -/
@[expose] def FrobEq (X : FRep ℂ (ZF K ι)) (R : FRep ℂ (Fin n → KF K ι))
    (h : Times n → R) : Prop :=
  ∀ᶠ v in degreeOne F, ∀ f ∈ frobs K ι v,
    ∑ i, act R (Pi.mulSingle i f) h = X.char f • h

theorem CenteredMatch.frobEq (hx : CenteredMatch n S X)
    {l : Filter (FinPlace F)} {powers : Set ℤ}
    (hl : degreeOne F ≤ l) (hp : 1 ∈ powers)
    (e : PacketEq R l powers S h) :
    FrobEq X R h := by
  filter_upwards [hl e,hx.traces.degreeOne] with v he hv f hf
  simpa only [hv f hf 1, zpow_one] using he f hf 1 hp

variable [PrimeDistribution K]

/-- Extension to all motions, using finite-dimensionality and windows. -/
theorem FrobEq.extend (e : FrobEq X R h) (hc : X.IsContinuous)
    (hr : R.IsContinuous) (reg : Regular R h)
    (hf : FiniteOrbit (act R) h Set.univ) (z : ZF K ι) :
    ∑ i, act R (Pi.mulSingle i z) h = X.char z • h := by
  obtain ⟨Y,hy,L,w,hw⟩ := reg.model hr hf
  let A : Option (Fin n) → FRep ℂ (ZF K ι)
    | none => X
    | some i => Y.comp (MonoidHom.mulSingle (fun _ ↦ ZF K ι) i)
  have ac : ∀ i, (A i).IsContinuous
    | none => hc
    | some i => hy.comp _ (continuous_mulSingle (A := fun _ ↦ ZF K ι) i)
  let B := ∀ i, End ℂ (A i)
  let D : B →ₗ[ℂ] (Times n → R) :=
    (∑ i, L ∘ₗ LinearMap.applyₗ w ∘ₗ LinearMap.proj (some i)) -
    (LinearMap.trace ℂ X ∘ₗ LinearMap.proj none).smulRight h
  have ker g : (fun i ↦ (A i).ρ g) ∈ LinearMap.ker D ↔
      ∑ i, act R (Pi.mulSingle i g) h = X.char g • h := by
    unfold D
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.sum_apply]
    simp_rw [hw]
    rfl
  refine (ker z).mp ((Submodule.span_le.mpr ?_) (tuple_mem_frob_span A ac e z))
  rintro _ ⟨f, ⟨v,hv,hf⟩, rfl⟩
  exact (ker f).mpr (hv f hf)

theorem CenteredMatch.mem_detMap (hx : CenteredMatch n S X)
    {m : (Fin n → ZF K ι) → ℂ} (hc : Continuous m)
    (he : ∀ (R : FRep ℂ (Fin n → KF K ι)) (hr : R.IsContinuous) (u : R),
      FrobEq X R (packet hc hr u) ∧ FiniteOrbit (act R) (packet hc hr u) Set.univ)
    (w : ⋀[ℂ]^n X) (hw : w ≠ 0) :
    m ∈ LinearMap.range (detMap X w) := by
  apply mem_of_packet _ (Submodule.closed_of_finiteDimensional _) hc
  intro Y hy cy u ℓ
  have hr := FRep.isContinuous_piBox cy
  obtain ⟨e,hf⟩ := he _ hr u
  have all := e.extend hx.continuous hr (regular_packet hc hr u) hf
  have all' (z : ZF K ι) :
      ∑ i, act _ (Pi.mulSingle i z) (packet hc hr u) =
        (X.comp (MonoidHom.inr _ _)).char z.2 • packet hc hr u := by
    rw [all]
    change X.char z • _ = X.char (1,z.2) • _
    simp [FRep.char,hx.compact z]
  obtain ⟨L,hL⟩ := rigid hx.simple_compact hx.dim hy all' w hw
  refine ⟨ℓ.comp L, ?_⟩
  funext g
  rw [act_apply, hL, detMap_apply, ← hx.compact_box g]
  rfl

theorem CenteredMatch.detMap_iff (hx : CenteredMatch n S X) [NeZero n]
    (w : ⋀[ℂ]^n X) (hw : w ≠ 0) (m) :
    m ∈ LinearMap.range (detMap X w) ↔
      IsSolution (motionPlacements K ι) (firstPowers n) S m := by
  constructor
  · rintro ⟨ℓ,rfl⟩
    exact hx.detMap_solution w ℓ
  intro hm
  refine hx.mem_detMap hm.1 (fun R hr u ↦ ?_) w hw
  have e := packetEq (l := cofinite) hm hr u
  have hp : 1 ∈ firstPowers n := ⟨le_rfl, by exact_mod_cast NeZero.one_le⟩
  exact ⟨hx.frobEq degreeOne_le_cofinite hp e,
    e.finiteOrbit hx.card (regular_packet hm.1 hr u) hr⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
