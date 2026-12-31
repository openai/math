module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ride
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Pass
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ETransportAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Gear.GearBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.PassTape
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.GearCases
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Double
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Finite
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArtinLaw

/-!
# Producing tape rides
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Blend Arith

namespace RideFactory
variable {L : ℝ} {f : Fixture L}


theorem places [HaveCanSpec] (B : Base) [B.Valid] : B.P.Valid := by
  have := fun p => HaveCanSpec.good (B.prime p)
  exact B.valid_P

theorem finite_good {I : Type} [Finite I] {R : I → Arith} [∀ i, IsDense (R i)]
    {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
    {M : Loom P Q} {w : Warp M} (h : w.Total) (s : w.Slide)
    (p : ∀ i, (P i).Valid) (q : Q.Valid) : w.Good := by
  have : ∀ i r, ((P i).spec r).Good := fun i _ => (p i).spec trivial
  have : ∀ r, (Q.spec r).Good := fun _ => q.spec trivial
  exact h.good s

theorem geared {R S : Arith} [IsDense R] {P : PrimePlaces R} {Q : PrimePlaces S}
    {G : Gear P Q} (h : G.Rigid) (d : G.Slides) (hp : 0 < G.mass)
    {T : ETape P L} (ht : T.Valid) (hq : Q.Valid) :
    ∃ r : Ride.Solo T Q,
      Ride.Single r G.lens ∧ r.M.mix.mass = G.mass ∧
      r.tape.mult = G.mass * (T.mult * G.lens.b) := by
  obtain ⟨t,e,⟨route⟩⟩ := G.loom.can_route (fun _ => T)
    (G.loom.mix.const _) (fun _ _ => h.total.can _) (fun _ _ => h.total.can _)
  exact ⟨⟨_, G.warp, t, route, finite_good h.total d.slide (fun _ => ht.places) hq,
    Loom.spins_of_total h.total G.vary, h.laws route hp ht.toLaws, hq⟩,
    ⟨rfl, rfl, hp⟩, rfl, e⟩

section Scale

theorem scale_tilt {R : Arith} (c : {x : ℝ // 0 < x}) (A : R.Bundle) (x : ℝ) :
    (A.scale c).tiltSup [] (c * x) = scaleE c (A.tiltSup [] x) := by
  unfold Bundle.tiltSup
  simp only [List.map_nil, List.sum_nil, EReal.coe_zero, add_zero]
  rw [(scaleE c).map_iSup]
  refine iSup_congr fun X => ?_
  rw [scaleE_apply, EReal.mul_sub_of_nonneg_of_ne_top ?_ (by simp)]
  · erw [Bundle.scale_d, mul_assoc, EReal.coe_mul]
    rfl
  · exact EReal.coe_nonneg.mpr c.property.le

abbrev Fac := {x : ℝ // 0 < x}

def factor (k : Fac) : Fac := ⟨(k : ℝ)⁻¹, inv_pos_of_pos k.property⟩

theorem cancel (k : Fac) : ↑(factor k) * (k : ℝ) = 1 :=
  inv_mul_cancel₀ k.property.ne'

/-- Undo scaling (choosing frequency log k). -/
theorem restore {R : Arith} (k : Fac) (A : R.Bundle) (x : ℝ) (e : EReal)
    (h : A.tiltSup [] (k * x) = (↑(k : ℝ) : EReal) * e) :
    (A.scale (factor k)).tiltSup [] x = e := by
  have h' := scale_tilt (factor k) A (k * x)
  rwa [h, ← mul_assoc, cancel, one_mul, scaleE_apply, ← mul_assoc, ← EReal.coe_mul,
    cancel, EReal.coe_one, one_mul] at h'

theorem vertical_anchor [VenueAPI] (v : Venue f) (k : Fac)
    (vp : (v.B.scale (factor k)).P.Valid) :
    ∃ T : ETape (v.B.scale (factor k)).P L, Anchor f.a T := by
  obtain ⟨t,ha⟩ := v.anchor
  let z := Lens.vertical k
  have h : Scaled z v.B.P (v.B.scale (factor k)).P := ⟨cancel k, fun _ => rfl⟩
  have l := h.rigid.laws (h.route t) one_pos ha.valid.toLaws
  refine ⟨h.tape t, ⟨l,vp⟩, ?_, ?_, ?_, ?_⟩
  · exact (mul_one _).trans ha.one
  · exact (h.route t).cheap h.rigid.total.toExact.laws (fun _ => ha.cheap)
  · intro X w hX x
    have hY : (z.box X).mass < w := by
      rw [Lens.mass]; exact hX
    have hs := (VenueAPI.shift v.B t ha.valid (Real.log k) X w hX hY x).1
    rw [Real.exp_log k.property, ha.slot hX] at hs
    exact restore k (t.S (z.box X) w) x _ hs
  · intro X w hX x
    have hY : (z.box X).mass < w := by
      rw [Lens.mass]; exact hX
    have hs := (VenueAPI.shift v.B t ha.valid (Real.log k) X w hX hY x).2
    rw [Real.exp_log k.property, ha.coda hX] at hs
    exact restore k (ha.valid.coda hY) x _ hs

end Scale
end RideFactory

open RideFactory

public theorem RideAPI.proof [Base.HaveRelay] [Base.HaveScaled] [HaveCanSpec]
    [LimitSpecAPI] [PassAPI] [ETape.TransportAPI] [ETape.DepthAPI]
    [VenueAPI] : RideAPI where
  amplify B _ {_} T h {x} hx := by
    let d := x / (T.mult * T.mult)
    have hd := div_pos hx (mul_pos h.mult_pos h.mult_pos)
    have hn := h.neutral hd.le
    have hr := h.rank hd.le
    have hp : 0 < (T.T d).rank := hr.symm ▸ mul_pos h.mult_pos hd
    obtain ⟨r,h₁,_,h₂⟩ := geared (Gear.amp_rigid _ _ hn hp) (Gear.amp_slides _ _) hp h h.places
    refine ⟨r,h₁,h₂.trans ?_⟩
    change (T.T d).rank * (T.mult * 1) = _
    rw [hr, mul_one, mul_right_comm, mul_div_cancel₀ x (mul_pos h.mult_pos h.mult_pos).ne']
  travel B _ {_} T h d := by
    obtain ⟨r,h₁,_⟩ := geared (Gear.travel_rigid _ d) (Gear.travel_slides _ _) one_pos h h.places
    exact ⟨r,h₁⟩
  pair B _ {_} T h := by
    have hq := (h true).places
    have hg := finite_good (Double.total B.P) (Double.slide _) (fun _ => hq) hq
    have hs := Loom.spins_of_total (Double.total B.P) (Double.vary _)
    exact ⟨⟨_,_,_, Double.route T, hg, hs,
      (h false).toLaws.bip (h true).toLaws, hq⟩, rfl, rfl, fun h => Eq.symm h⟩
  zoom v z := by
    let k : Fac := ⟨z.k,z.kpos⟩
    have h := Base.HaveScaled.good v.good (factor k)
    have := h.valid
    have hp := places (v.B.scale (factor k))
    refine ⟨⟨_,h,vertical_anchor v k hp⟩, fun T ht => ?_⟩
    have sg : Scaled z v.B.P (v.B.scale (factor k)).P :=
      ⟨cancel k, fun _ => rfl⟩
    obtain ⟨r,h₁,h₂,_⟩ := geared sg.rigid sg.slides one_pos ht hp
    exact ⟨r,h₁,h₂⟩
  limit {I} U _ {_ f} v := by
    obtain ⟨B,h,j,hd⟩ :=
      Base.HaveRelay.dense_exists_good U (fun i => (v i).B) (fun i => (v i).good)
    have := h.valid
    have vp := places B
    have sp (p) :
        (j.prime p).Spec (fun i => (v i).B.P.spec p) (B.P.spec p) := by
      have : ∀ i, ((v i).B.P.spec p).Good := fun i => (places _).spec trivial
      have : (B.P.spec p).Good := vp.spec trivial
      intro _ _ x
      exact LimitSpecAPI.dense (j.prime p) (fun i => (v i).B.P.spec p) (B.P.spec p) x
    let g : Gates j.p (fun i => (v i).B.P) B.P := ⟨j.prime, sp⟩
    obtain ⟨q,hs⟩ := PassAPI.build g
    choose t a using fun i => (v i).anchor
    have ht := VenueAPI.smooth U v t (fun i => (a i).valid) (fun i => (a i).one)
    refine ⟨⟨B,h,hs.anchor ht a vp⟩, fun T hv h1 => ?_⟩
    obtain ⟨s,vs,_,⟨r⟩⟩ := hs.tape (VenueAPI.smooth U v T hv h1) vp
    exact ⟨⟨_,_,_,r,hs.good,hs.spins,vs⟩,rfl,rfl,fun h => h⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
