module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.BitPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Midpoint

/-!
# Thermal inputs

In raw coordinates, before amplification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT Shear
open OAI.NumberTheory.Transcendence.Schanuel.ComplexGL
open Filter
open scoped Matrix.Norms.L2Operator

variable [OperatorBounds] {F : ThermalInput} {X Y : Safe F.b.arch} (L : PeriodBounds.FlagTests.FlagTemplateLaws F.C)

section
variable {ι : Type} {b : ChargeScale ι} {X : Safe b.arch} {g : Tube X}

omit [OperatorBounds] in
lemma tight_glide (u : ∀ i, Uni (g i)) : AdmissibleGate.Tight b.arch (glide g).mat := by
  refine .of_on (.of_forall fun i => ValuationType.on_arch.mpr ?_)
  rw [(floats_uni u).mat, level_unitary (u i)]
  exact (CStarRing.norm_of_mem_unitary (u i)).le

omit [OperatorBounds] in
lemma tight_glide_back (u : ∀ i, Uni (g i)) : AdmissibleGate.Tight b.arch (glide g).back := by
  change AdmissibleGate.Tight b.arch (invG (glide g)).mat
  rw [← glide_inv (floats_uni u)]
  exact tight_glide (fun i => (u i).inv)

end

include L

lemma hall_keys {t : ℝ} {x : Hall F.C X} (p : PeriodBounds.FlagTests.TapProd F.C t X x)
    (hy : Y.Warm) :
    ExactKeys (x ⊠ F.C.ghz Y t t) := by
  intro g _ u
  have w := uni_blocks u
  refine L.tap_ctrl p (L.val_wire hy t) _ (tight_glide w) (tight_glide_back w) ?_
  intro i j k h
  rw [(floats_uni w).mat,level_unitary (w i)]
  exact (block_apply ..).trans (ite_eq_right h)

lemma hall_haar (h : X.Warm) (t : ℝ) :
    Haar (F.C.ghz X t t) :=
  fun _ u => L.run_wire _ (tight_glide u) (tight_glide_back u) h t

lemma radiates_ghz (n) (Q : Type) [Finite Q] [Nonempty Q]
    (h : (F.page n Q).Warm) (u : ℝ) :
    Radiates F n u (F.C.ghz (F.page n Q) (F.k*u) (F.k*u)).toCell := by
  have e := (L.val_wire h (F.k*u)).symm
  rw [PeriodBounds.FlagTests.Track.wireAt, PeriodBounds.FlagTests.Track.lat_wire] at e
  unfold Radiates
  simp_rw [← Gen.wire_pulse]
  refine ⟨((Scroll.wire _ _ _ ?_).arch _ _).rad,e⟩
  exact FlagTests.Track.wire_cap F.C.mood (b := fun _ => F.k*u) (.const _)

lemma hall_flick [F.MatchedTemperature] (n : ℕ) (hx : (F.page n Quart).Warm) (hy : (F.page n Bit).Warm)
    {R u v a : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) (ha : 0 ≤ a) (r : OffDiagonal) :
    let x := F.C.ghz (F.page n Quart) (F.k*u) (F.k*u)
    let y := F.C.ghz (F.page n Bit) (F.k*v) (F.k*v)
    dist (run (flick F n r (Low.half F.k a)) (x ⊠ y)) (x ⊠ y) ≤
      √(2^n) * F.k * (Low.width R * Real.exp (-(a/2) / Low.width R)) := by
  intro x y
  rw [← Zone.dist_toCell, Zone.toCell_run, Zone.toCell_pack]
  exact flick_bound F n ExteriorCost.MidpointBound.of_estimates r
    (le_max_left ..) (le_max_of_le_right hu) (le_max_of_le_right hv) (by positivity : 0 ≤ a/2)
    (radiates_ghz L n _ hx u) (radiates_ghz L n _ hy v)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
