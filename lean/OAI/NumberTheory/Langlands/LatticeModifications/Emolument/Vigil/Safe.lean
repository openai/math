module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Wages
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Agreement
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race

/-! # Authorization: through zoom -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

namespace Vigil

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable (v : Vigil x U y)

abbrev reg (i : I) (A : Badges) := v.wallet (v.year i) A
abbrev tag (i : I) (A : Badges) := v.q.booklet.sticker (v.year i) A

/-- Badge in safe year. -/
structure Safe (i : I) (A : Badges) (h : ℝ) : Prop where
  ok : v.ok i A
  pos : 0 < v.W
  backed : ∀ᶠ j in (v.year i).f, v.Backed i j h
  fiscal : ∃ g, (v.reg i A).Fiscal g
  printable : (v.reg i A).Printable (holders v.a.h)

variable {v} {i : I} {h : ℝ} {A : Badges} {r : v.Fee}

namespace Safe

variable (s : v.Safe i A h)
include s

lemma good : ∀ᶠ j in (v.year i).f, (v.k j).Good v.fuel A :=
  s.backed.mono fun _ b => b.sparks.mono s.ok.subset

lemma deep {z} (z₀ : 0 ≤ z) (le : z ≤ h + v.W) :
    (v.reg i A).crate.Deep z :=
  ⟨z₀, s.backed.mono fun _ b => show 1 * z ≤ _ by rw [one_mul]; exact le.trans b.wide⟩

lemma room (b : v.Bounded h r) : (v.reg i A).crate.Room r :=
  ⟨b.2.1, h, s.deep b.1 (le_add_of_nonneg_right s.pos.le), b.2.2⟩

lemma full (b : v.Bounded h r) : (v.reg i A).Full r (v.tag i A r) :=
  Register.Printable.full s.printable (s.room b)

lemma settles_and_page (b : v.Bounded h r) :
    Settles (v.year i) v.k v.a.T v.fuel A (fun _ x => r (v.G.loc x))
        (v.tag i A r) ∧
      ∃ B, v.Page (v.year i) A h r B := by
  obtain ⟨_,f⟩ := s.fiscal
  obtain ⟨B,e,inside,k₁,k₂,c⟩ := settles_inside (T := v.a.T) (site := fun _ => v.G.loc)
    s.good f.special.healthy (s.room b) (s.full b)
  exact ⟨⟨B,e,inside,k₁,k₂⟩, B, e, inside, c h b.2.2⟩

end Safe

namespace Painted

open CategoryTheory.Langlands

variable [LocalCore C] [SemTensor C] [TailTensor C]
variable (paint : v.Painted)
include paint

lemma good : v.q.Good :=
  let ⟨_,_,_,w,p⟩ := paint
  w.good p

lemma pos : 0 < v.W := paint.good.imprint.pos

lemma backed (h : ℝ) :
    ∀ᶠ i in U.f, ∀ᶠ j in (v.year i).f, v.Backed i j h := by
  have vp := paint.pos
  have valid : v.a.d.Valid := paint.good.printing.valid
  have sync := valid.sync
  obtain ⟨_,_,_,w,p⟩ := paint
  filter_upwards [v.a.epoch.fixed, sync, w.episodes, p.rigid,
    v.a.epoch.eventually_iff.mp (w.deep ((h + v.W) / v.W))]
    with i fixed sync episode rigid deep
  obtain ⟨_,weather,_,_⟩ := rigid
  have ep := episode _ weather
  filter_upwards [fixed, sync, ep.morning.good, deep] with j fixed sync sparks deep
  have width : (v.a.h j).width = v.W := w.ground.width j
  rw [width, mul_div_cancel₀ _ vp.ne'] at deep
  exact {
    same := fixed
    wide := deep
    width := width
    sleeve := w.ground.sleeve j
    sal := (ep.equipped j).sal
    sparks := sparks
    bands := fun hj => ⟨by rw [sync.badges]; exact hj.subset, hj.face, hj.slots⟩ }

lemma safe (h : ℝ) :
    ∀ᶠ i in U.f, ∀ A, v.ok i A → v.Safe i A h := by
  filter_upwards [paint.backed h, paint.good.imprint.alignment] with i backed align A ok
  exact ⟨ok, paint.pos, backed, (align A ok).1, (align A ok).2.1⟩

lemma exists_ready (b : v.Bounded h r) :
    ∃ d, v.Ready h r d :=
  ⟨fun V A => Classical.epsilon (v.Page V A h r), (paint.safe h).mono fun _ safe A ok =>
    Classical.epsilon_spec ((safe A ok).settles_and_page b).2⟩

variable [PrintingKit]
variable {a : I → Tokens} {m : I → Marker} {z}

lemma page (o : PIT.OrdMark v.s₀ z a m) :
    ∀ᶠ i in U.f, v.ok i (a i).pay ∧ Reads v.a.b (v.year i) a (a i).pay :=
  (PrintingKit.claims paint.good.printing).page (PrintingKit.ord o)

lemma seen (o : PIT.OrdMark v.s₀ z a m) :
    ∀ᶠ i in U.f, v.Seen i (a i) ∧ v.Numbered i (a i).pay (m i) := by
  apply v.a.epoch.eventually_iff.mpr
  have rate := (PrintingKit.claims paint.good.printing).rate o
  filter_upwards [paint.page o, paint.good.imprint.alignment,
    v.a.epoch.eventually_iff.mp (paint.page o), v.a.epoch.eventually_iff.mp rate]
    with i read align page rate
  filter_upwards [read.2.page, read.2.paid, (align _ read.1).2.2, page, rate]
    with j wire paid coin page rate
  refine ⟨⟨page.1, ?_⟩, ?_⟩
  · rw [paid]; exact wire
  · rw [paid] at rate ⊢
    exact (coin.2.trans rate).symm

end Painted

end Vigil
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
