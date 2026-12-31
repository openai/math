module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.JointHeat
import OAI.NumberTheory.Langlands.JointTensor
import OAI.NumberTheory.Langlands.Tits.Heating
import OAI.NumberTheory.Langlands.EN.HeatKick
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.EntropySplit

/-!
# Probe laws

Extraction and the reduced coordinate are compatible readouts.
Winding gates preserve the joint direction and fix every sufficiently
heated point (under the stated caps).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab

variable {H : Geo finiteKit} {T : ℝ}


section Wind
variable {A M : Lab finiteKit} {N : ALab finiteKit} (f : A → M → N)
  {x : State H (Scene A N.lab M)}

private lemma joint_high (ht : 0 ≤ T) :
    High (noiseShift A N M) ((joint H A N.lab M).ray 0 T) (-T) := by
  rw [joint_spec _ _ _ _ ht]
  exact ((high_anchor H _ le_rfl).onSnd _).onFst _

private def reader : Map (Scene A N.lab M) N.lab :=
  ⟨fun r => f r.1.1 r.2, trivial⟩

variable [Control H]

private lemma joint_low (ht : 0 ≤ T) :
    Low N (reader f) ((joint H A N.lab M).ray 0 T) 0 := by
  rw [joint_spec _ _ _ _ ht]
  let g : Map (A.prod M) N.lab := ⟨fun r => f r.1 r.2, trivial⟩
  have h : Low N g (anchor H A T ⊗ₑ 0) 0 := by
    rw [←anchor_zero]
    exact ((lowAll_anchor H _ _).mono ht).tens (lowAll_anchor H _ _) N g
  have h' := (h.snd (anchor H N.lab (-T))).push
    ((Gate.swap12 ..).trans (Gate.assoc ..).symm) (reader f) (fun _ => rfl)
  rwa [push_trans, push_swap12, push_assoc_symm] at h'

public lemma wind_joint :
    SendsDir (wind A N M f) (joint H A N.lab M) (joint H A N.lab M) :=
  fun _ ht => (joint_low f ht).shift ((joint_high ht).mono (neg_nonpos.mpr ht)) _


public lemma wind_fix (lo : LowAll x 0) (hi : High (noiseShift A N M) x T)
    {s : ℝ} (hs : 0 ≤ s) (big : T ≤ s) :
    push (wind A N M f) ((joint H A N.lab M).ray x s) =
      (joint H A N.lab M).ray x s := by
  have l := (lo N (reader f)).ray (joint ..) (r:=0)
    (fun _ ht => by rw [mul_zero];exact joint_low f ht) hs
  have h := hi.ray (joint ..) (r:=-1)
    (fun _ ht => by rw [mul_neg_one];exact joint_high ht) hs
  exact l.shift (h.mono (by linarith)) _

public lemma deficit_wind :
    deficit T (push (wind A N M f) x) = deficit T x := by
  rw [deficit, deficit, (wind_joint f).busemann]

public lemma reduced_wind :
    reduced T (push (wind A N M f) x) = reduced T x := by
  rw [reduced, reduced, deficit_wind, lon_push, dist_push_zero]

public lemma extract_wind (ht : 0 ≤ T) (lo : LowAll x 0) (hi : High (noiseShift A N M) x T) :
    extract T (push (wind A N M f) x) = extract T x := by
  rw [extract, extract, ← (wind_joint f).ray, wind_fix f lo hi (by positivity) (by linarith)]

end Wind


variable {A N M : Lab finiteKit}

public lemma dist_extract_le (x y : State H (Scene A N M)) :
    dist (extract T x) (extract T y) ≤ dist x y :=
  (dist_split_snd_le ..).trans (Tits.ray_dist_le ..)

public lemma abs_reduced_sub_le (x y : State H (Scene A N M)) (ht : 0 ≤ T) :
    |reduced T x - reduced T y| ≤ dist x y := by
  have eq z : reduced T z = ((chamber H A N M).dir ((0, -T), -(T / 2))).psi 0 z := by
    rw [Tits.psi, reduced, reduced_form z ht]
  rw [eq, eq]
  exact Tits.abs_psi_sub ..

public theorem readAPI : ReadAPI where
  extract_ok g T ht _ := by
    have := g.control
    have := g.split
    exact ⟨{
      read := extract T
      lip := dist_extract_le
      grow ea en x y hy := (joint_grow _ x ea en y hy).1
      steady _ _ f _ := extract_wind f ht
    }, rfl⟩
  reduced_ok g T ht _ := by
    have := g.control
    have := g.split
    exact ⟨{
      read := reduced T
      lip x y := abs_reduced_sub_le x y ht
      grow ea en x y hy := (joint_grow _ x ea en y hy).2.2
      steady _ _ f _ _ _ := reduced_wind f
    }, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
