module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Visor
import OAI.NumberTheory.Langlands.LatticeModifications.PorticoMap

/-! # Visor back law and price scaling -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Visor

open ArithmeticGeometry.Langlands

open AG _root_.OAI.NumberTheory.Langlands.Witt Matrix

variable {p : ℕ} [Fact p.Prime] {n D : ℕ}

local notation "O" => unitBall (Tilt p (Cp p))
local notation "A" => AinfC p
local notation "L" => Laurent p O
local notation "R" => FrameC p
local notation "G" => Ghost p O

lemma shade_turn (a : ℤ) (x : Fin n → L) :
    shade (turn p a ∘ x) = Lat.mapVec (pfrobPow O p a) (shade x) :=
  funext fun _ => (Ghost.map_laurent _ _).symm

lemma mem_turn' (a : ℤ) (x : Fin n → L) (X : Lat p n O) (h : shade x ∈ X.sub) :
    shade (turn p a ∘ x) ∈ (X.map (pfrobPow O p a)).sub := by
  rw [shade_turn]
  exact (X.baseMap (pfrobPow O p a) ⟨_, h⟩).property

lemma mem_turn (a : ℤ) (x : Fin n → L) (X : Lat p n O) :
    shade (turn p a ∘ x) ∈ (X.map (pfrobPow O p a)).sub ↔ shade x ∈ X.sub := by
  refine ⟨fun h => ?_, mem_turn' a x X⟩
  have h := mem_turn' (-a) _ _ h
  have hx : turn p (-a) ∘ (turn p a ∘ x) = x := by
    funext i; simp [←turn_add, turn_zero]
  rwa [← Lat.map_comp, ← pfrobPow_add, neg_add_cancel, pfrobPow_zero, Lat.map_id, hx] at h

/-- Back action in Laurent coordinates. -/
def stride (D : ℕ) (W : Glass p n) (x : Fin n → L) : Fin n → L :=
  MatUnit.aut W (turn p (-D) ∘ x)

lemma stride_surj (D : ℕ) (W : Glass p n) : Function.Surjective (stride D W) := by
  intro y
  obtain ⟨x, rfl⟩ := (MatUnit.aut W).surjective y
  exact ⟨(turn p (-D)).symm ∘ x, congrArg (MatUnit.aut W) (by funext i; simp)⟩

lemma shade_aut (W : Glass p n) (x : Fin n → L) :
    shade (MatUnit.aut W x) =
      MatUnit.aut (MatUnit.map (algebraMap _ _) W) (shade x) :=
  (MatUnit.aut_map ..).symm

lemma mem_stride (D : ℕ) (W : Glass p n) (x : Fin n → L) (X : Lat p n O) :
    shade (stride D W x) ∈ ((basePair D W).back X).sub ↔ shade x ∈ X.sub := by
  rw [stride, shade_aut, Hasse.Pair.back, Lat.gauge, Lat.mem_transport_iff]
  rw [basePair]; dsimp only
  rw [LinearEquiv.symm_apply_apply, mem_turn]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Fin n ≃ ι) (k : ℤ)
  (Y : Fr p ι) (D : ℕ) (W : Glass p n)

lemma beam_aut (x : Fin n → L) :
    beam e k Y (MatUnit.aut W x) = beam e k (Y * twirl k (refocus e W)) x := by
  have h : (twirl k (refocus e W)).val =
      (W.val.map (ray p k)).submatrix e.symm e.symm :=
    Matrix.ext fun _ _ => ray_turn ..
  change Y.val *ᵥ (ray p k ∘ _ ∘ e.symm) = _ *ᵥ _
  rw [Units.val_mul, h, ← Matrix.mulVec_mulVec,
    Matrix.submatrix_mulVec_equiv]
  rw [show (ray p k ∘ x ∘ e.symm) ∘ e.symm.symm = ray p k ∘ x by funext i; simp]
  exact congrArg _ (funext fun i => (ray p k).map_mulVec W.val x (e.symm i))

lemma beam_stride (x : Fin n → L) :
    beam e k Y (stride D W x) =
      beam e (k-D) (Y * twirl k (refocus e W)) x := by
  rw [stride, beam_aut]
  let f := (Y * twirl k (refocus e W)).val.mulVec
  refine congrArg f (funext fun i => ?_)
  exact congrArg Frame.of (turn_add p k (-D) (x (e.symm i))).symm

lemma visible_back (X : Lat p n O) :
    visible e k Y ((basePair D W).back X) =
      visible e (k-D) (Y * twirl k (refocus e W)) X := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x, rfl⟩ := stride_surj D W x
    exact ⟨x, (mem_stride D W x X).mp hx, (beam_stride ..).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, (mem_stride D W x X).mpr hx, beam_stride ..⟩

variable (p)

lemma tilt_log (x : O) :
    Real.log ‖pfrobPow O p k x‖ = (p:ℝ)^k * Real.log ‖x‖ := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [pfrobPow_succ, pfrob_apply, norm_pow, Real.log_pow, ih,
      add_comm, zpow_one_add₀ hp, mul_assoc]
  | pred k ih =>
    apply mul_left_cancel₀ hp
    rw [←Real.log_pow, ←norm_pow, ←pfrob_apply, ←pfrobPow_succ, sub_add_cancel, ih,
      ← mul_assoc, ←zpow_one_add₀ hp, add_comm 1, sub_add_cancel]

lemma boxPhi_red (x : A) :
    WittVector.constantCoeff (boxPhi p k x) = pfrobPow O p k (WittVector.constantCoeff x) := by
  rw [boxPhi_eq, Witt.frob_zpow]
  exact WittVector.map_coeff (pfrobPow O p k) x 0

variable {p} {C H C' H' : Lat p n (unitBall (Tilt p (Cp p)))} {r : ℕ} {d : ℝ}

lemma portico_visible
    (P : Portico (p := p) (V := Lat.Vec p n O) C.sub H.sub C'.sub H'.sub .id r d)
    (hc : Bounded C) (hh : Bounded H') :
    Portico (visible e k Y C) (visible e k Y H) (visible e k Y C') (visible e k Y H')
      .id r ((p:ℝ)^k * d) :=
  (P.comap_id shade hc hh).smap _ (pfrobEquiv O p ^ k) (boxPhi_red _ _)
    _ (tilt_log _ _) (beam e k Y) (beam e k Y) (beam_inj ..) (beam_inj ..) _ (fun _ => rfl)

lemma portico_scaled
    (P : Portico C.sub H.sub C'.sub H'.sub .id r d)
    (hc : Bounded C) (hh : Bounded H') (a b z : ℤ) (hz : z + a = b) :
    Portico (visible e k Y (shrinkBy a C)) (visible e k Y (shrinkBy b H))
        (visible e k Y (shrinkBy a C')) (visible e k Y (shrinkBy b H'))
      (((p:ℚ)^z) • LinearMap.id) r ((p:ℝ)^k * d) := by
  rw [visible_shrink, visible_shrink, visible_shrink, visible_shrink]
  have hp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (portico_visible e k Y P hc hh).map _ _ (smul_right_injective _ (zpow_ne_zero a hp))
    (smul_right_injective _ (zpow_ne_zero b hp)) _ ?_
  intro x
  change (p:ℚ)^z • (p:ℚ)^a • x = (p:ℚ)^b • x
  rw [←mul_smul, ←zpow_add₀ hp, hz]

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Visor
