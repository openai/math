module

public import OAI.NumberTheory.Langlands.WD.MapFss
public import OAI.NumberTheory.Langlands.WD.String
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.MapWeil
import OAI.NumberTheory.Langlands.WD.MapReflection
import OAI.NumberTheory.Langlands.WD.MapString
import OAI.NumberTheory.Langlands.WD.MapOps
import OAI.NumberTheory.Langlands.WD.MapFiltration
import OAI.NumberTheory.Langlands.StringHom
import OAI.NumberTheory.Langlands.Jordan.WeightFunction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Scalar extension and scaling of monodromy
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W)


open Module End

private theorem iso_scale_closed [IsAlgClosed k] {a : k} (ha : a ≠ 0) :
    D.Iso (D.scale a) := by
  obtain ⟨n, hn, hc⟩ := D.openKer.exists_central_power
  let x := frob W ^ n
  have hxc (g : W) : Commute (D.r.ρ x) (D.r.ρ g) := by
    unfold x; rw [map_pow]; apply hc
  have hi := Jordan.zpow_natCast_injective (k := k)
    (one_lt_pow₀ (one_lt_q (W := W)) hn.ne')
  rw [Nat.cast_pow] at hi
  obtain ⟨F, hF, hC, hN⟩ := Jordan.exists_scaling
    (A := D.r.ρ x) ((Group.isUnit x).map D.r.ρ) _
    (pow_ne_zero _ (cast_q_ne_zero W)) hi a ha
  have hr : D.r.ρ x * D.N = ((q W : k) ^ n) • (D.N * D.r.ρ x) := by
    have hd : deg x = n := by simp [x]
    exact LinearMap.ext fun v => by rw [mul_apply, D.relation, hd, zpow_natCast]; rfl
  exact ⟨Equiv.ofLinear (LinearMap.GeneralLinearGroup.toLinearEquiv hF.unit)
    (fun g => LinearMap.congr_fun (hC _ (hxc g)).eq)
    (fun v => LinearMap.congr_fun (hN _ hr) v)⟩

/-- Deligne's scaling argument, descending via Noether–Deuring if necessary. -/
theorem iso_scale {a : k} (ha : a ≠ 0) : D.Iso (D.scale a) := by
  let σ := algebraMap k (AlgebraicClosure k)
  apply (iso_map_iff (σ := σ)).mp
  rw [map_scale]
  exact iso_scale_closed _ ((map_ne_zero σ).mpr ha)

variable {l : Type} [Field l] [CharZero l] (σ : k →+* l)

theorem unipotent_map : (D.map σ).unipotent = D.unipotent.map σ :=
  unipotent_eq _ (D.unipotent_spec.map σ)

theorem U_map : (D.map σ).U = D.U.map σ := by
  rw [U, unipotent_map]; rfl

theorem map_fss : D.fss.map σ = (D.map σ).fss := by
  rw [fss, fss, unipotent_map, map_untwist]

theorem map_model (b : ℕ) : ((D.model b).map σ).Iso ((D.map σ).model b) := by
  unfold model
  apply (map_pi_iso σ _).trans
  refine Iso.pi fun i => ?_
  exact (map_string σ _ _ _).trans ((D.map_top_iso σ _).string _ _ _)

theorem split_map_iff : (D.map σ).Split ↔ D.Split := by
  have hd : (D.map σ).r.dim = D.r.dim := D.r.dim_map σ
  rw [Split, hd, Split, ← iso_map_iff (σ := σ)]
  exact ⟨fun e => e.trans (D.map_model σ _).symm, fun e => e.trans (D.map_model σ _)⟩

variable {D} in
theorem Split.map (h : D.Split) : (D.map σ).Split := (split_map_iff ..).mpr h

end OAI.NumberTheory.Langlands.WD
