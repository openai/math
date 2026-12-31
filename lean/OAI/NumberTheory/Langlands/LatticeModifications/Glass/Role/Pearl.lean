module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio
public import OAI.NumberTheory.Langlands.LatticeModifications.Gem

/-!
# One resolved array
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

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
  {P : Reserve} {v : Viewport U}

open Station

variable (X : Role U r) (b : Audio f C P v) (s : Tint)

abbrev grid (f : Fleet R p) (i : I) :=
  r.facets (f.gears S.chassis) X.A i

def cash (i) :=
  r.cashbox (f.gears S.chassis) X.A (X.play b s) i

lemma cash_pos (i) : 0 < X.cash b s i := Station.cashbox_pos ..

lemma cash_eq (i) : X.cash b s i = (X.play b s).mass i * X.grid f i := rfl

lemma mass_eq (i) : (X.play b s).mass i = (X.real b).mass i * X.factor s := by
  change X.d.stretch r i (_ * ((r.s i).tip (-s)).weight _) _ =
    X.d.stretch r i _ _ * _
  rw [Drum.stretch_eq, Drum.stretch_eq, Schedule.tip_weight, factor]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, ← mul_assoc]
  -- first exponent schedule
  rw [mul_assoc _ (P.mass ..)]
  rfl

lemma cash_scale (i) : X.cash b s i = X.cash b 0 i * X.factor s := by
  rw [cash_eq, cash_eq, mass_eq, play_zero]
  ring

omit [GenericKit.{0}] [VelocityKit.{0}] in
lemma active_tip (h : X.active) :
    X.d.Good (r.tip (-s)) U X.t := by
  intro n
  exact ⟨(h n).fast, (h n).compact, (h n).strict, (h n).spread⟩

/-- Offsets sampling arrays. -/
structure Pearls (f : Fleet R p) (s : Tint) extends
    (r.tip (-s)).Dots U (f.gears S.chassis) X.A

set_option backward.isDefEq.respectTransparency.types false in
/-- Cap in the generic. -/
structure Jewelry (o : X.Pearls f s) extends
    (r.tip (-s)).Gem U (f.gears S.chassis) X.A o.toDots (X.play b s)

def Selection (f : Fleet R p) (s : Tint) (o : X.Pearls f s) : Prop :=
  ∀ {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    {P : Reserve} {v : Viewport U}
    (b : Audio f C P v), Nonempty (X.Jewelry b s o)

lemma pearls [U.CI] (gems : f.Gems.{u} l) (a : X.active) :
    ∃ o, X.Selection f s o := by
  obtain ⟨o, go⟩ := (gems (X.valid.tip (-s))).2
  refine ⟨⟨o⟩, ?_⟩
  intro C _ _ _ _ _ _ _ _ _ b
  exact (go b.vox b.has _ _ _ (active_tip X s a)).map Jewelry.mk

variable {X b s} {o : X.Pearls f s}

lemma Jewelry.counts {k d} (g : X.Jewelry b s o) (e : X.A.slots = {k})
    (fast : r.Fast U X.A k d) :
    Tendsto (fun i => X.cash b s i / (X.aerial b).unit i / r.sideMass i d *
      ∏ j, ((r.x d).speed (r.micro i d) * r.walk d j)) U.f
      (𝓝 (X.rate * X.factor s)) := by
  have h : X.rate * X.factor s = ((r.s0).tip (-s)).sigma X.A := by
    simp [rate, factor, Schedule.tip_sigma]
  rw [h]
  exact g.ratio e fast

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
