module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Snow
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.GrillProof

/-!
# Grill issues Era tests

`Roasts` from the coupon grilling theorem on actual outpost categories.
The griller takes a strict inner aperture; here choose any such aperture
that still has tube width `W` at the test depth.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open CategoryTheory.Langlands

open Almanac Anchor Filter
open scoped Ac

section
variable {I : Type} {U : UFrame I}
    {C : I → Ac.{0}} [GenericKit.{0}] [Serre.Available.{0}]
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    {V : ∀ i, FB (C i)}
    {x y : ∀ i, Sb (gen _ (V i))}

private lemma tube_congr (S : Sound U)
    (e : ∀ᶠ i in U.f, x i = y i) (W : I → ℝ) (h : ℝ) :
    S.tube W x h = S.tube W y h := by
  have eq : S.sub (S.tubeRaw W x h) = S.sub (S.tubeRaw W y h) :=
    S.sub_congr (e.mono fun i hi => congrArg (genTail _ _) hi)
  unfold Sound.tube Sound.capture
  simp only [eq]

end

private lemma inner {W j D : ℝ} {q : Fare} (f : q.Fits j)
    (d : 0 < D) (w : 0 < W) (h : W < (j - q.1 - q.2) * D) :
    ∃ k < j, q.Fits k ∧ W ≤ (k - q.1 - q.2) * D := by
  have p := (div_lt_iff₀ d).mpr h
  refine ⟨q.1 + q.2 + W/D, by linarith, ⟨f.1,f.2.1,by linarith [div_pos w d]⟩, ?_⟩
  rw [← div_le_iff₀ d]
  linarith

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {B : Backdrop} (o : Outpost B)
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (l : S.Scope o.p)

theorem roasts [StarTensor o.C] [WindowTensor o.C] : Roasts o l := by
  constructor
  intro q b s I V _ t m r Q d Ω D W p reg hc gd dp wp cmp
  let _ : ∀ i, StarTensor ((stage o I).C i) := fun _ => ‹StarTensor o.C›
  let _ : ∀ i, WindowTensor ((stage o I).C i) := fun _ => ‹WindowTensor o.C›
  let _ : ∀ i, Subsingleton (Eval ((stage o I).C i)) := fun _ => o.scalar
  have voc : (stage o I).Vocally :=
    fun _ => ⟨⟨o.tuner,o.geo,o.choir,o.rep,o.vocal⟩,rfl⟩
  have g {v} :=
    grillTheorem p.ordinary p.native voc reg.issues reg.part hc (d := d) gd (v := v)
  have e : ∀ᶠ i in V.f, (Q.printer r t).sale reg.part d i =
      redirect o S (r.shipment i).w (Q.sale d i) :=
    reg.route.mono fun i h => Q.receipt_eq r (t := t) reg.part h d.port d.q d.c
  have mv (v : Viewport V) (h : ∀ i, v.width i = 1) : v.Macro :=
    ⟨1,one_pos,.of_forall fun i => (h i).ge⟩
  refine ⟨hc,fun v h => ?_,?_⟩
  · obtain ⟨rate,q⟩ := (g (mv v h)).1
    refine ⟨rate,Tendsto.congr' ?_ q⟩
    exact e.mono fun i e => congrArg (fun x =>
      rk x / ((r.cap o (fun _ => t) t r.A).sound v).unit i) e
  · intro v h L cover
    obtain ⟨k,lt,f,w⟩ := inner gd.fits dp wp cmp
    refine le_trans (tube_congr _ e _ _).ge ((g (mv v h)).2 lt f dp w ?_)
    rw [p.x,p.y,p.w] at cover
    intro x m
    exact Surface.down' _ (cover x m) (mul_le_mul_of_nonneg_right lt.le dp.le)

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
