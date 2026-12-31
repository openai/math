module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Zones
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Have
public import OAI.NumberTheory.Langlands.PlacePt.DOn
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Excess
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Leaf-gate inputs to angular synthesis (interface)

Fix a base Lie quotient in a tower. We want bounds uniform in the finer
stage where the pressure surface is used. The leaf method only needs the
`mobile` hypotheses (of the Zone criterion) for

* small patches measured after projection to the base;
* orbits of an infinity stabilizer.

We also supply the finer partition used by the actual CM paint:
fine at the base, also reading a specified Artin quotient by label.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Angular Tiles FundamentalCurve TimeGroup LieQuotient

variable {B : Base} {T : Tower B} {q : LieQuotient T.K} {c : Backdrop T}

namespace Leaf

/-- Patches measure spacetime resolution after projection to the base. -/
def Close (h : q ≤ c.q) (P : ℝ) (z w : c.sky.Z) : Prop :=
  TimeGroup.map (projOfLE h) (z⁻¹ * w) ∈ expBox (Real.exp (-4 * P))

/-- Pane resolution including closed supports. -/
structure Resolved (h : q ≤ c.q) (P : ℝ) {E : GField} (hf : artin T.K E ≤ c.q)
    {X : Shape c.sky} (px : Pixel X) (rep : px.pane → c.sky.Z) : Prop where
  supported : px.Supported
  mem (i) : X.thick (rep i) ≠ 0
  strict (i) {z} (hz : (px.shape i).thick z ≠ 0) : (px.shape i).thick z = X.thick z
  close (i) {z} (hz : z ∈ tsupport (px.shape i).thick.toFun) : Close h P (rep i) z
  label (i) {z} (hz : z ∈ tsupport (px.shape i).thick.toFun) :
    toArtin hf z.2 = toArtin hf (rep i).2

/-- Ribbon membership factors through the base. -/
def Based (h : q ≤ c.q) (r : Ribbon c.sky) : Prop :=
  ∀ k, projOfLE h k = 1 → k ∈ r.D.H

variable [B.Valid] [T.Valid] [HaveStabilizers]

/-- Orbit relation for a place point. -/
def orbit (c : Backdrop T) (x : PlacePt T.K) : Setoid c.sky.Z where
  r z w := z⁻¹ * w ∈ x.DOn c.q.proj
  iseqv := by
    refine ⟨by simp, ?_, ?_⟩
    · intro z w h; simpa using! (x.DOn c.q.proj).inv_mem h
    · intro z w u h h'
      simpa [mul_assoc] using! (x.DOn c.q.proj).mul_mem h h'

def zones (h : q ≤ c.q) (P : ℝ) : Zones c.sky where
  patch := {s | ∀ z ∈ s, ∀ w ∈ s, Close h P z w}
  walks := {r | ∃ x : PlacePt T.K, (∃ v, x.rational = .infinite v) ∧ r = orbit c x}

theorem realizable (h : q ≤ c.q) (P : ℝ) : (zones h P).Realizable := by
  rintro r ⟨x, -, rfl⟩
  exact (x.DOn c.q.proj).isClosed'.preimage (continuous_fst.inv.mul continuous_snd)

/-- Leaf method fee and mesh estimates on all ribbons based at one Lie level,
with costs uniform in the finer stage. -/
structure Canopy (q : LieQuotient T.K) (m : ℕ) : Prop where
  energy {c : Backdrop T} {h : q ≤ c.q} {r : Ribbon c.sky} (hr : Based h r)
      (s : Side) {b : Band} (hb : b.Good) :
    (r.slot s b).Regular ∧ (r.slot s b).energy ≤ b.cost s m
  slope {c : Backdrop T} {h : q ≤ c.q} {r : Ribbon c.sky} (hr : Based h r)
      {S : Static} {F : Surface c.sky S} (he : F.Excess)
      (s : Side) {b : Band} (hb : b.Good) {A} (x : (F.slot (r.slot s b)).Cut A) :
    (↑((r.slot s b).energy - b.cost s m * (1 - rk x) ^ (3/4 : ℝ)) : EReal) ≤
      (F.fee _).bill x
  pixel {c : Backdrop T} {h : q ≤ c.q} {r : Ribbon c.sky} (hr : Based h r)
      {P : ℝ} (hP : 1 ≤ P) {E : GField} (hf : artin T.K E ≤ c.q)
      (hd : PNT.logRD E ≤ P ^ 2) (s : Side) (b : Band) :
    ∃ (px : Pixel (r.slot s b)) (rep : px.pane → c.sky.Z), b.Good →
      Resolved h P hf px rep ∧
      (∀ i, (px.shape i).Regular) ∧
      ∑ i, (px.shape i).energy ≤ b.cost s m P
  pays [B.R.NeutralTensor] {c : Backdrop T} [c.Valid] {h : q ≤ c.q} {r : Ribbon c.sky}
      (hr : Based h r) {S : Static} {F : Surface c.sky S} (hf : F.SlotLaw)
      {a : MountOp S B.R} (ha : a.Valid)
      {A : T.Atlas} [A.Valid] [A.Unit]
      {D : LowDeck (c.seat A) a F} (hd : D.Good)
      (s : Side) {b : Band} (hb : b.Good) {P : ℝ} (hP : 1 ≤ P) :
    (zones h P).Pays F (r.slot s b) P m (b.cost s m)

end Leaf

class HaveLeaf : Prop extends HaveScene where
  canopy {B : Base} [B.Valid] {T : Tower B} [T.Valid] (q : LieQuotient T.K) :
    ∀ᶠ m in Filter.atTop, Leaf.Canopy q m

end OAI.NumberTheory.Langlands.GaloisReciprocity
