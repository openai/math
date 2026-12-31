module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.Purse
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race

/-!
# Horizontal account identity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

omit [GenericKit] in
lemma zoom_eq {B B' : Tray} (n : B.Names) (n' : B'.Names)
    (s : B ⊆ B') {b : Badge} (h : b ∈ B.badges) :
    B.badgeZoom b = B'.badgeZoom b := by
  rcases (Tray.of_badge h).1 with ⟨t,ht,e⟩
  unfold Tray.badgeZoom Tray.zoom
  rw [← e,n.lookup ht,n'.lookup (s ht)]

namespace Tape

open Custodian

/-- Spark account memo. -/
def Memo (x : Tape P D) : Prop :=
  ∀ {a b : s.Record}, a.Sound → b.Sound → b.Enlarges a →
    ∀ {e}, 0 < e → ∀ {A}, A ⊆ a.tray.badges →
      ArrowEq ((x.spark a e).send A) ((x.spark b e).send A) ∧
      HEq ((x.spark a e).stamp A) ((x.spark b e).stamp A)

variable (D) (t : Terrain l y) (q : Fuel) (A : Badges)
  {g : Mirror.Gear} {M : Type*} (site : t.poses A → M)

/-- Repackaged account of a single badge pile. -/
def line {B V : g.N} {w : Sigils}
    (tier : ℕ → Set (t.poses A))
    (stamp : Epic.Stamp g B (D.parcel S w)) (send : Mor B V) :
    Account g M V where
  amb := B
  send := send
  stall := {
    Pose := t.poses A
    tier := tier
    tag := site
    seed v := stamp.red (D.rect t w v)
    width := 1
    mass := stamp.factor * w.mass
    unit := stamp.factor * t.unit q.gears w
    width_pos := one_pos
    mass_pos := mul_pos stamp.pos w.mass_pos
    unit_pos := mul_pos stamp.pos (t.unit_pos ..) }

lemma line_eq {B V B' V' : g.N} {w w' : Sigils}
    {stamp : Epic.Stamp g B (D.parcel S w)} {send : Mor B V}
    {stamp' : Epic.Stamp g B' (D.parcel S w')} {send' : Mor B' V'}
    (e : w = w') (h : ArrowEq send send') (s : HEq stamp stamp')
    {tier tier'} (hh : tier = tier') :
    V = V' ∧ HEq (line D t q A site tier stamp send) (line D t q A site tier' stamp' send') := by
  cases hh; cases e; cases h; cases s; exact ⟨rfl,.refl _⟩

variable {D A}

/-- Account entries agree on a subrecord. -/
lemma Memo.acct (m : x.Memo) {a b : s.Record}
    (ha : a.Sound) (hb : b.Sound) (he : b.Enlarges a) {e : ℝ} (e₀ : 0 < e)
    (h : A ⊆ a.tray.badges) :
    (P.actor.chart a).book.v A = (P.actor.chart b).book.v A ∧
    HEq ((x.spark a e).acct t q A site) ((x.spark b e).acct t q A site) := by
  have coh := m ha hb he e₀ h
  have w : A.withZoom a.tray.badgeZoom = A.withZoom b.tray.badgeZoom :=
    Badges.withZoom_congr fun _ hi => zoom_eq ha.names hb.names he.sub (h hi)
  refine line_eq D t q A site w coh.1 coh.2 ?_
  rw [w]

end Tape
end Lander

end OAI.NumberTheory.Langlands.LatticeModifications
