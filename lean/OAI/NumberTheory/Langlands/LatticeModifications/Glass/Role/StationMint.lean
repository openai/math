module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Bounce
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeStation

/-!
# Minting any ready stand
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
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open Crystal

variable [U.CI] (pier : Pier.{u} f l) {X : Role U r} {b : Audio f C P v}

include pier

lemma pigment (act : X.active) :
    Drum.Tinting U X.d r b.vox (f.gears S.chassis) P X.A X.t :=
  pier.tint r b.vox b.has _ _ _ _ _ X.valid act

lemma snug_shift (act : X.active) {s t : Tint} (le : ∀ a ∈ X.A, s a ≤ t a)
    {x T h} (g : X.snug b s x T h) :
    X.snug b t x T h := by
  intro ε he
  filter_upwards [g _ (div_pos (mul_pos he (X.factor_pos t)) (X.factor_pos s))]
    with i hi pose hp
  refine (gap_mono_left ?_ _).trans ((hi pose hp).trans_eq ?_)
  · exact genTail_mono _ _ ((pigment pier (b := b) act).mono _ _ le i pose)
  · rw [mass_eq, mass_eq]
    have := X.factor_pos s
    field_simp

omit pier [U.CI] in
lemma gate_le {s : Tint} {T x h} {p q : (X.aerial b).Pic v} (sold : X.Sold b s T h p)
    (e : ((X.aerial b).sound v).Shows x q) (hit : X.snug b s x T h) :
    p ≤ q :=
  sold.le (Capsule.Snug.paid hit _ e)

lemma cheap {N : Stand r.v Z} (stall : X.Stall N)
    (g : X.Ready b N)
    {t u : Tint} (le : t ≤ u) {z} (hz : z ∈ wing N.cone) h :
    X.board b N u z h ≤ X.board b N t z h := by
  obtain ⟨x, e, f⟩ := snug_for g.rich hz t h
  exact gate_le (g.rich.sold hz u h) e
    (snug_shift pier stall.active (fun _ _ => le _) f)

lemma assured_mint {N : Stand r.v Z} (stall : X.Stall N)
    (g : X.Ready b N) : X.Mint b N where
  toReady := g
  mono := cheap pier stall g
  scale s {z} hz h := by
    obtain ⟨z', hz', -, hz''⟩ := N.goodCone.between hz one_pos zero_lt_one
    rw [one_smul] at hz''
    obtain ⟨n, court⟩ := stall.good.court X.valid.flight pier.ok pier.ahead stall.slots.le
      (fun a => X.valid.toll a)
    rw [show X.factor s = Real.exp (∑ a ∈ X.A, ((0 : Tint) a - s a)) by simp [factor]]
    refine (pigment pier (b := b) stall.active).rank (s := 0) (s' := s) (n := n)
      (a := X.board b N 0 z h) (a' := X.board b N s z h)
      (hs := X.play_valid b 0) (hs' := X.play_valid b s) ?_
      (g.rich.sold hz 0 h) (g.rich.sold hz s h)
    filter_upwards [court] with i ci x hx
    exact ci _ hz' _ (v.width_pos i) x (N.jobs_anti r X.A (fun i => (v.width_pos i).le) hz'' hx)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
