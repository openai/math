module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.QuantumWire
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ThermalInputs
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Calibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.IsometricGauge

/-!
# Carry up prices

Raw readings and thermal-bit prices in the amplified cloud.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT Shear
open Filter Topology

section dome

variable [OperatorBounds] [Stabilize.{1,1}] {F : ThermalInput} [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  (M : Mask (Safe F.b.arch)) {X Y : Safe F.b.arch}

lemma dome_haar (h : X.Warm) (t : ℝ) : Haar (Dome.ghz F.C M X t t) := by
  intro g u
  rw [Dome.ghz, ← Dome.put_run (C := F.C)]
  apply congrArg _; apply CoreState.val_injective
  exact hall_haar F.C.jarLeague h t g u

lemma dome_keys {t : ℝ} {x : CoreState (Hall F.C) X}
    (p : PeriodBounds.FlagTests.TapProd F.C t X x.val) (h : Y.Warm) :
    ExactKeys (Dome.put M x ⊠ Dome.ghz F.C M Y t t) := by
  rw [Dome.ghz, ← Dome.put_pack (C := F.C)]
  intro g m u
  rw [← Dome.put_run (C := F.C)]
  apply congrArg _; apply CoreState.val_injective
  exact hall_keys F.C.jarLeague p h g m u

end dome

section flask

variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] (n : ℕ)

lemma coolant_haar (Q : Type) [Finite Q] [Nonempty Q] (t) : Haar (quantumWire F n Q t) :=
  dome_haar F.Bin (F.warm_page n Q) _

variable (X Q : Type) [Finite X] [Nonempty X] [Finite Q] [Nonempty Q]

lemma flask_keys {b t v : ℝ} (h : b ≤ v) (k : v ≤ t) :
    ExactKeys (F.flask n X b t ⊠ quantumWire F n Q v) :=
  dome_keys F.Bin (x := Hall.tint F.C (F.page n X) _ _)
    (.ghz (F.warm_page n X) (F.k_mono h) (F.k_mono k))
    (F.warm_page n Q)

variable [F.MatchedTemperature]

lemma quote {R u v : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) :
    Quote (quantumWire F n Bit u) (quantumWire F n Bit v) R := by
  apply quote_mk
  intro a ha r
  rw [withBit,quantumWire,F.zip_flask,quantumWire,ThermalInput.flask,ThermalInput.flask,Dome.ghz,Dome.ghz,
    ← Dome.put_pack (C := F.C), ← Dome.put_run (C := F.C),Dome.dist_put]
  exact hall_flick F.C.jarLeague n (F.warm_page n Quart) (F.warm_page n Bit) hu hv ha r

end flask

variable [InterpolationSystem] [Digit] {F : ThermalInput} [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  {n : ℕ} {Q X : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
  [Fintype X] [DecidableEq X] [Nonempty X]

lemma reader_tuned {b t v : ℝ} (h : b ≤ v) (k : v ≤ t) :
    Tuned (reader F n X Q b t v) :=
  (flask_keys F n X Q h k).tuned

local notation "Target" => Dome F.C F.Bin

variable [F.MatchedTemperature] {R : ℝ}

lemma quick {Y : Safe F.b.arch} {x : Target Y} {u v : ℝ}
    (hu : |u| ≤ R) (hv : |v| ≤ R)
    (ctrl : ExactKeys (x ⊠ quantumWire F n Bit v)) :
    GatePriceControl x (quantumWire F n Q u) (quantumWire F n Bit u) (Low.C R) (Low.s R / F.k) := by
  apply (quote F n hu hv).swift ctrl
  unfold withBit quantumWire
  rw [F.zip_flask]
  exact coolant_haar F n (Q × Bit) u

lemma modest_inputs
    (A : Set (Target (F.page n (X × Q))))
    (h : ∀ a ∈ A, ∃ (x : Target (F.page n X)) (u v : ℝ),
      a = run (F.zipG n X Q) (x ⊠ quantumWire F n Q u) ∧ |u| ≤ R ∧ |v| ≤ R ∧
      ExactKeys (x ⊠ quantumWire F n Q v) ∧ ExactKeys (x ⊠ quantumWire F n Bit v)) :
    Modest A (Low.s R / F.k) := by
  have : Mask.Full F.Bin := ⟨F.lower,F.poly⟩
  apply Modest.from_swift ThermalInput.MatchedTemperature.charge (Low.rate_pos ..) (Low.rate_le ..)
    (Low.C_pos R).le (Real.sqrt_nonneg (F.unit n ^ 2 * (((2*R)^2 + (2*R)^2) * width Q)))
  · intro a ha
    obtain ⟨x,u,v,rfl,hu,hv,k,-⟩ := h a ha
    refine ⟨_,k.tuned,Real.le_sqrt_of_sq_le ?_⟩
    rw [dist_run,dist_pack_left,quantumWire,quantumWire,F.dist_flask_sq n Q le_rfl le_rfl]
    have hw := width_nonneg Q
    have w : (u - v)^2 ≤ (2*R)^2 := by
      rw [sq_le_sq]
      exact (abs_sub _ _).trans (by linarith [le_abs_self (2*R)])
    gcongr
  · intro a ha
    obtain ⟨x,u,v,rfl,hu,hv,k,b⟩ := h a ha
    exact ⟨_,_,_,rfl,k.glaze.left,quick hu hv b⟩

lemma modest_readers (R : ℝ) : Modest (readers F n X Q R) (Low.s R / F.k) :=
  modest_inputs _ (by
    rintro _ ⟨_,_,_,h,h1,h2,rfl⟩
    exact ⟨_,_,_,rfl,h2,h1,flask_keys F n X Q h le_rfl,flask_keys F n X Bit h le_rfl⟩)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
