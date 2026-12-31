module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lip
import OAI.NumberTheory.Langlands.LatticeModifications.Soak

/-! Local calibration of landmark charts. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X : Space k} {a t l u : ℕ} {A B : CommAlgCat.{0} k}
  {f : X ⟶ marked p k σ w} {y : pt k ⟶ X}
  (r : MarkRange w a t l) (hf : marked.MapsBounded f a)

namespace Bearing

variable {d : pt k ⟶ stand t l f y} (b : Bearing d)

open Wring Depth

variable (s : (l : ℕ∞) + a + a ≤ u) (e : (t : ℕ∞) ≤ u)


section equations
variable [PerfectRing A p]

lemma clutch_turn (h : teich p k n E l A) :
    (clasp ..).app ((dive r hf d).app h) =
      shot l ((Gauge.F σ (b.roam h))⁻¹ * b.roam h) := by
  rw [shot,map_mul,map_inv,ghostGauge.rat_F,rat_roam,
     ← stand_std ((landmark r hf d).app h)]
  exact Witness.clutch (b.at_turn r hf h)

private lemma beam_shot (x : teich p k n E (l+(u-t)) A) :
    (beam r hf s e).app ((kick ..).app ((b.lip r hf e).app x)) =
      shot l ((Gauge.F σ (float ((rear u r).app x)))⁻¹ * b.roam ((face u r).app x)) := by
  let z := (kick ..).app ((b.lip r hf e).app x)
  let h := (face u r).app x
  let K := float ((rear u r).app x)
  have cap : z.val.1 = ofGauge u (latSpace.std p n E A)
      ((ghostGauge.rat (K⁻¹ * b.roam h))⁻¹) := by
    rw [← map_inv,mul_inv_rev,inv_inv]
    exact cap_shot ..
  refine ((balance r hf s e z).gauge (clutch_turn r hf b h) cap).trans ?_
  change ofGauge _ _ (fx σ _ * _) = shot l ((Gauge.F σ K)⁻¹ * b.roam h)
  rw [← ghostGauge.rat_F, ← map_mul,shot,map_mul (Gauge.F σ),map_inv,
      mul_assoc,mul_inv_cancel_left]


/-- Conservation of minimum digit order through the two equations. -/
private lemma same (h h' : teich p k n E l A) (K K' : teich p k n E u A)
    (cap : shot u ((b.roam h')⁻¹ * float K') = shot u ((b.roam h)⁻¹ * float K))
    (head : shot l (b.roam h') = shot l ((Gauge.F σ (float K))⁻¹ * b.roam h))
    (m : A) (hm : level m (Gauge.F σ (float K)) = 1) :
    (Wet m h ∧ Wet m K) ↔ (Wet m h' ∧ Wet m K') := by
  rw [roam,roam, ← mul_assoc] at head
  constructor
  · rintro ⟨i,j⟩
    have s := detect (b := m) head (by rw [map_mul,map_mul,map_inv,hm,i.high, inv_one,one_mul,mul_one])
    exact ⟨s,detect cap (by simp [roam,i.high,j.high,s.high])⟩
  · rintro ⟨i,j⟩
    have s := detect (b := m) head.symm (by simp [hm,i.high])
    exact ⟨s,detect cap.symm (by simp [roam,i.high,j.high,s.high])⟩

variable [JetDigitIso p k n E]

private lemma order [IsDomain A] [ValuationRing A]
    (x y : teich p k n E (l+(u-t)) A) (hx : ∀ i, ¬ IsUnit (teich.vector x i))
    (hy : (b.lip r hf e).app y = (b.jolt r hf s e).app ((b.lip r hf e).app x))
    (m : A) : Wet m x ↔ Wet m y := by
  apply contraction x y hx _ m
  intro w c g dvd
  have eq := congrArg (pb.fst ..).app hy
  rw [← Space.comp_app (jolt ..),jolt_fst] at eq

  change (b.cap r u).app y = (b.cap r u).app x at eq
  rw [cap_shot,cap_shot] at eq
  have h := congrArg (pb.snd .. ≫ b.pen.quill).app hy
  rw [← Space.comp_app (jolt ..),jolt_snd,Space.comp_app,quill_app,
      Space.comp_app,beam_shot] at h
  have hl := Nat.cast_pos.mp (r.pos.trans_le r.le)
  have ht := Nat.cast_pos.mp r.pos
  rw [wet hl ht,wet hl ht]
  rw [wet hl ht] at g
  exact b.same _ _ _ _ eq (by rw [shot,rat_roam]; exact h) w
    (weaker dvd (high_F _ g.2.high))

end equations

end Bearing

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
    [LocalDegreeAPI k] [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [JetDigitIso p k n E] [JetDigitLaw p k n E] [JetHomotopy p k n E]
    [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
    [JoltAPI p k n E]

lemma chart_floor {d : pt k ⟶ stand t l f y} (b : Bearing d)
    (s : (l : ℕ∞) + a + a ≤ u) (e : (t : ℕ∞) ≤ u)
    (h : orient t l f = floor r hf s e) :
    ChartAt (landmark r hf d) (teich.origin ..) (teich.orient ..) (standOrient ..) := by
  rw [← b.lip_zero r hf e,b.chart_jolt r hf s e h]
  exact JoltAPI.clean (b.rimOrient_strong r hf e) _ _
    (fun _ _ _ _ => b.order r hf s e)


variable (p k n E)

theorem landmarkLaw [LoftLaw p k n E] [IsAlgClosed k] [PointMarkerAPI p k n E] :
    LandmarkLaw p k n E where
  chart r _ _ hf _ d := by
    obtain ⟨b⟩ := bearing r hf d
    exact chart_floor r hf b _ _ (LoftLaw.formula r hf)

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch

