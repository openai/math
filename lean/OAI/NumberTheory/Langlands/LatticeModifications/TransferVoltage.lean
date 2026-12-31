module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MerActor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Voltage
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch

/-!
# Voltage via any actor to actual frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharP K p] [PerfectRing K p]

lemma Tag.norm_theta_residual (x : WB p K) :
    ‖(residual p K).theta x‖ = ‖WittVector.constantCoeff x.witt‖ := by
  let t := residual p K
  let f : WB p K →+* K := WittVector.constantCoeff.comp WB.witt
  have key (y) (hy : f y = 0) : t.theta y = 0 := by
    by_contra he
    obtain ⟨z,hz⟩ := t.theta_surjective (t.theta y)⁻¹
    obtain ⟨a,ha⟩ := (t.theta_eq_zero (1-y*z)).mp
      (by rw [map_sub,map_one,map_mul,hz,mul_inv_cancel₀ he,sub_self])
    have h := congrArg f ha
    rw [show t.α = p from rfl] at h
    rw [map_sub,map_one,map_mul,hy,zero_mul,sub_zero,map_natCast,map_mul,map_natCast,
      CharP.cast_eq_zero, zero_mul] at h
    exact one_ne_zero h
  have e := key (x - WB.teich p (f x)) (by rw [map_sub]; simp [f])
  rw [map_sub,sub_eq_zero] at e
  change ‖t.theta x‖ = ‖f x‖
  rw [e,norm_theta_teich]

namespace Wall.Scene.MerTune

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {x : C.MerTune F.osc} {v : C.Tune F.osc} {a : S.Changes F.osc.WB}

lemma Transfer.adapts (h : x.Transfer v.mer a) (i : S.Panel) :
    ((S.profile i.1).step i.2).Adapts (C.tag i) (x.tail i)
      ((h.fit.actor i.1).edge i.2 : _) := by
  change Gauge.Pole (x.tail i * (Gauge.map (algebraMap _ _) ((a i.1).1 i.2).1)⁻¹) _
  have he : Gauge.map (algebraMap _ _) ((a i.1).1 i.2).1 =
      (v.mer.tail i)⁻¹ * x.tail i := h.src _ _
  rw [he,mul_inv_rev,inv_inv,mul_inv_cancel_left]
  exact v.size_mer.tail i

lemma Transfer.voltage_spec (h : x.Transfer v.mer a) (i : S.Panel) :
    let r := ‖(C.tag i).theta (((S.profile i.1).step i.2).lowMinor ((a i.1).1 i.2).2)‖
    0 < r ∧ x.voltage i = -Real.log r := by
  let s := (S.profile i.1).step i.2
  let t := C.tag i
  let g : s.Edge t.mer := ((h.fit.actor i.1).edge i.2 : _)
  have he : (Step.Edge.notes s t s.factor false g).det = t.theta (s.lowMinor g.dst) := by
    rw [Step.Edge.notes_det,g.across.block_eq]
    rfl
  have hv : x.voltage i = g.pitch s.factor false := (h.adapts i).voltage
  rw [Step.Edge.pitch] at hv
  dsimp only
  change 0 < ‖t.theta (s.lowMinor g.dst)‖ ∧ x.voltage i = -Real.log ‖t.theta (s.lowMinor g.dst)‖
  rw [← he]
  exact ⟨norm_pos_iff.mpr (g.notes_det_ne _ _), hv⟩

end Wall.Scene.MerTune
end OAI.NumberTheory.Langlands.LatticeModifications
