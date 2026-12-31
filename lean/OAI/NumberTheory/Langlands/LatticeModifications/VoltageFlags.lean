module

public import OAI.NumberTheory.Langlands.LatticeModifications.VocalFlags
public import OAI.NumberTheory.Langlands.LatticeModifications.KitRep.FlagMatch
public import OAI.NumberTheory.Langlands.Flutter

/-!
# Assembling a voltage flag

Suppose we have assigned flags to the singing beams and the thermal
beams at each rate, together with an anchor flag for the pilot. Then
there's an explicit formula `siren` combining them with known scalars
to compute the voltage flag. Flag matching across junctions passes
through this formula, and a Gaussian error bound at each singer input
passes to a Gaussian error bound for the whole leaf.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open EN Lab

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {K : LabelKit} {N : Ac.{0}} [Tensor N]

namespace KitRep
variable (D : KitRep K N) (S : WireSys N) [S.Complete] [S.Independent]
    (h : Chassis c) (R : RateAtlas K) (x : Chip) (m : Micro) (l : m.Leaf)
    (pilot : ℝ)

def siren
    (sing : ∀ r, S.Flag (D.wire (R (h.rate x m l r) m.msgLab)))
    (hum : ∀ r, S.Flag (D.wire (R (h.rate x m l r) (m.spareLab (h.Axis m l r)))))
    (anchor : S.Flag (D.wire (m.anchorLab R))) :
    S.Flag (D.wire (h.leafLab R x m l)) :=
  ((D.flags S).mul (anchor.scale |pilot|)
    ((D.flags S).weave (Parts.pack (h.rowLab R x m l))
      (fun r => ((D.flags S).act ((R (h.rate x m l r)).mul _ _)
        ((D.flags S).mul (sing r) (hum r))).scale (x.leafAmp m l)))).scale (m.M ^ 2)

variable {S}
    {sing sing' : ∀ r, S.Flag (D.wire (R (h.rate x m l r) m.msgLab))}
    {hum : ∀ r, S.Flag (D.wire (R (h.rate x m l r) (m.spareLab (h.Axis m l r))))}
    {anchor : S.Flag (D.wire (m.anchorLab R))}

theorem matched_siren
    {I : Type*} {T : I → WireSys N} [∀ i, (T i).Complete] [∀ i, (T i).Independent]
    {g : S.Junction T} {U : UFrame I} (hg : g.Valid U)
    {sing₁ : ∀ i r, (T i).Flag (D.wire (R (h.rate x m l r) m.msgLab))}
    {hum₁ : ∀ i r, (T i).Flag (D.wire (R (h.rate x m l r) (m.spareLab (h.Axis m l r))))}
    {anchor₁ : ∀ i, (T i).Flag (D.wire (m.anchorLab R))}
    (hs : ∀ r, g.Matched U (sing r) (fun i => sing₁ i r))
    (hh : ∀ r, g.Matched U (hum r) (fun i => hum₁ i r))
    (ha : g.Matched U anchor anchor₁) :
    g.Matched U (D.siren S h R x m l pilot sing hum anchor)
      (fun i => D.siren (T i) h R x m l pilot (sing₁ i) (hum₁ i) (anchor₁ i)) := by
  unfold siren
  refine .scale hg (D.matched_flags_mul hg (ha.scale hg _ (abs_nonneg _))
    (D.matched_flags_weave hg _ (fun r => ?_))) _ (sq_nonneg _)
  exact .scale hg (D.matched_flags_act hg _ (D.matched_flags_mul hg (hs r) (hh r)))
    _ (by positivity)

theorem flutter_siren
    (hm : ∀ A, S.mass (D.wire A) = 1)
    {ε : h.Row m l → ℝ} (hs : ∀ r, (sing r).Flutter (sing' r) (ε r)) :
    (D.siren S h R x m l pilot sing hum anchor).Flutter
      (D.siren S h R x m l pilot sing' hum anchor)
      ((m.M ^ 2) ^ 2 * (x.leafAmp m l) ^ 2 * ∑ r, ε r) := by
  rw [mul_assoc, Finset.mul_sum, ← zero_add (∑ r, (x.leafAmp m l)^2 * ε r)]
  unfold siren
  refine Score.Flutter.scale (D.flutter_flags_mul (.refl _ (hm _))
    (D.flutter_flags_weave _ (fun r => ?_))) (sq_nonneg _)
  apply Score.Flutter.scale _ (by positivity)
  rw [← add_zero (ε r)]
  exact D.flutter_flags_act _ (D.flutter_flags_mul (hs r) (.refl _ (hm _)))

end KitRep

namespace Vocal.Good

open CategoryTheory.Langlands

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
    [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    [VelocityKit.{0}] [BT.AptAPI.{0}]
    {G : Geo K} {D : KitRep K N} {f : TFun N (FB C)}
    {V : Vocal (D.seq f.core) G} (hv : V.Good)

open RateAtlas.Family

include hv

theorem pennant_take_beamTens {R : RateAtlas K} {A B : Lab finiteKit}
    (a : RayBeam (R.Family G A)) (b : RayBeam (R.Family G B)) (w : PosReal) :
    V.pennant ((beamTens a b).take w) =
      (D.flags (f.seq (genT C)).wireSys).act ((R w).mul A B)
        ((D.flags (f.seq (genT C)).wireSys).mul (V.pennant (a.take w)) (V.pennant (b.take w))) := by
  rw [← hv.pennant_tens, ← hv.pennant_push]
  rfl

theorem pennant_voltage
    {p : Nat.Primes} {R : RateAtlas K} {h : Chassis c} (Q : Choir R G p)
    (x : Chip) {m : Micro} {l : m.Leaf} (t : Tuner)
    (S : h.Songs p m l) :
    V.pennant ((Q.vibe t S).voltage x) =
      D.siren (f.seq (genT C)).wireSys h R x m l ((Q.vibe t S).pilot x)
        (fun r => V.pennant ((Q.sing m (h.msg t m l r) (S r)).take (h.rate x m l r)))
        (fun r => V.pennant ((m.hum (R := R) _).take (h.rate x m l r)))
        (V.pennant ((RayBeam.anchors R G (Lab.ofFinite Bool)).take m.anchorRate)) := by
  rw [Vibe.voltage, hv.pennant_scale, abs_of_nonneg (sq_nonneg m.M), Vibe.leaf]
  unfold Chassis.leafLab
  rw [hv.pennant_tens, Vibe.pilotBeam]
  unfold Micro.anchorLab
  rw [hv.pennant_scale, Vibe.rowPart, hv.pennant_pi]
  unfold KitRep.siren
  refine congrArg (fun a => Score2.scale a (m.M ^ 2)) ?_
  apply congrArg
  apply congrArg
  funext r
  rw [Vibe.rowBeam]
  unfold Chassis.rowLab
  rw [hv.pennant_scale, abs_of_pos (show 0 < x.leafAmp m l by positivity)]
  refine congrArg (fun a => Score2.scale a (x.leafAmp m l)) ?_
  exact hv.pennant_take_beamTens ..

end Vocal.Good
end OAI.NumberTheory.Langlands.LatticeModifications
