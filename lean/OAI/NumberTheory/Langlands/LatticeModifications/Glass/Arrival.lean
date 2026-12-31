module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Day.Turn.Layover
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Playbill

/-!
# Matching stage cues
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

open Chorale

variable {d : Day Z (Ax S)}

/-- Theater scheduled at today's point and beat vector. -/
structure Day.Site (d : Day Z (Ax S)) (h : Theater N v) : Prop where
  here : h.z = d.center
  step : h.step = d.step

def Day.Turn.piece (t : d.Turn) (b : Audio f C P v)
    (X : Role U r) (N : Stand r.v Z) (c : Cast Z) :=
  part b X N d.z c.tint t.packet t.timing.stencil d.point t.b d.w d.slack

def Day.ensemble (d : Day Z (Ax S)) (b : Audio f C P v)
    (X : Role U r) (N : Stand r.v Z) :=
  part b X N d.z 0 d.fast default d.point (d.x+d.y) d.w d.slack

lemma Day.relax (m : X.Mint b N) {s : Tint} (low : d.slack.tint ≤ s)
    {p} (hp : p ∈ N.cone) {height : ℝ} (fits : height ≤ d.through)
    (z) (e : p = d.z • z) :
    (curtain (m.sail low hp) (Z.card * d.book.P) height).val ≤
      d.slack.relax (page b X N d.z) s z height := by
  subst p
  have fee : height + Z.card * d.book.P ≤ d.slack.high := by
    rw [d.ceiling]
    exact add_le_add_left fits _
  exact inf_le_inf le_rfl (Snapshot.val_le.mpr ((m.sail low hp).dear.mono fee))

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma Cast.tint_nonneg (c : Cast Z) {s} (hs : 0 ≤ s) : 0 ≤ c.tint s :=
  (voice_zero c.embed).ge.trans (voice_mono _ _ hs)

namespace Role.Fire

variable {pitch : Pitcher h.Seat} {T : X.Tickets b h.Seat}
  {w : h.Wave} {x : X.Vox b} {s : Z → ℝ}

lemma dock (t : d.Turn) (site : d.Site h)
    (fire : Fire d.book c pitch T)
    (hs : 0 ≤ s) (lit : w.Lit d.book c (c.tint s))
    (tag : ∀ᶠ i in U.f, dunk (v.width i * t.slide) (w.batch c T i) = x i) :
    (t.piece b X N c).Dock s x := by
  have fl := d.floor (c.tint_nonneg hs)
  obtain ⟨-, q, showq, land, -⟩ := fire.run w fl lit
  have lower := (fire.mint.sail fl.le h.center).spot land t.top_le
  change ((X.aerial b).sound v).sub x ≤ _
  rw [((showq.lower t.slide).congr tag).val]
  exact le_trans (Snapshot.val_le.mpr lower)
    (Day.relax fire.mint fl.le h.center t.top_le _ site.here)

lemma ends (site : d.Site h)
    (fire : Fire d.book c pitch T)
    (lit : w.Lit d.book c 0)
    (tag : ∀ᶠ i in U.f, w.batch c T i = x i) :
    (d.ensemble b X N).Dock 0 x := by
  have fl := d.floor le_rfl
  obtain ⟨-, q, showq, land, -⟩ := fire.run w fl lit
  change ((X.aerial b).sound v).sub x ≤ _
  rw [(showq.congr tag).val]
  exact le_trans (Snapshot.val_le.mpr land)
    (Day.relax fire.mint fl.le h.center (height := d.through) le_rfl _ site.here)

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma gather {C : Ac.{u}} [Abel C] [EMeasured C] {X : C} {a : Shutter X}
    {ι : Type} (L : Finset ι) (f : ι → Snapshot a) :
    (L.sup f).val = L.sup (fun i => (f i).val) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert j L _ ih => rw [Finset.sup_insert, Snapshot.val_sup, ih, Finset.sup_insert]

lemma barrier (t : d.Turn) (site : d.Site h)
    (m : X.Mint b N) (low : d.slack.tint ≤ c.tint s)
    {a} (ha : a ∈ Set.Icc 0 (1-d.Q.ε)) :
    ((stops Z).sup (wall (m.crossing h low) (Z.card*d.book.P) (t.plan ha).price)).val ≤
      (t.piece b X N c).cues.given s a := by
  rw [gather]
  apply Finset.sup_le
  intro g hg
  exact le_trans
    (Day.relax m low (h.jog g)
      (height := t.b + d.w * (a + Timing.gain t.packet d.beat g))
      ((t.plan ha).price_bound g hg)
      (d.point + d.w • jog d.beat 0 g)
      (by rw [site.here, site.step]; exact jog_shift ..))
    (Finset.le_sup
      (b := (jog d.beat (0 : Z × Ax S → ℝ) g, Timing.gain t.packet d.beat g))
      (f := fun r : ((Z × Ax S → ℝ) × ℝ) => d.slack.relax (page b X N d.z) (c.tint s)
        (d.point + d.w • r.1) (t.b + d.w * (a+r.2)))
      (t.timing.fee_neighbor hg))

lemma lift (t : d.Turn) (site : d.Site h)
    (fire : Fire d.book c pitch T)
    (hs : 0 ≤ s) (lit : w.Lit d.book c (c.tint s))
    (play : w.Playing c t.ratio)
    (tag : ∀ᶠ i in U.f, dunk (v.width i * t.slide) (w.batch c T i) = x i) :
    (t.piece b X N c).Lift d.Q.ε s x where
  dock := fire.dock t site hs lit tag
  rises a ha := by
    have fl := d.floor (c.tint_nonneg hs)
    obtain ⟨-, q, showq, -, run⟩ := fire.run w fl lit
    have any (η) (e : h.step = η) (p : Flightplan (Ax S) η d.book t.ratio)
        (start) (allows : p.Allows start t.top) :
        X.board b N (c.tint s) h.z start ≤
          lower t.slide q ⊔ (stops Z).sup
            (wall (fire.mint.crossing h fl.le) (Z.card*d.book.P) p.price) := by
      subst η
      exact run play p allows
    have go := Snapshot.val_le.mpr
      (any _ site.step (t.plan ha) _ (t.allows ha))
    rw [site.here, Snapshot.val_sup, ← ((showq.lower t.slide).congr tag).val] at go
    exact le_trans go (sup_le_sup le_rfl (barrier t site fire.mint fl.le ha))

end Role.Fire

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
