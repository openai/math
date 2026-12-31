module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Carve
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Meet

/-!
# Joint assay authorization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument Filigree

variable {y : ℕ → S.QuakeShape}

namespace Theatre

variable {g : Rise l Unit} {α : Type} [Fintype α]
  (T : Theatre h U y) (G : Legend.Patch l) (a : α → District g)
  (rate : α → ℚ) (o : α → Ribbon m.outpost S)

/-- Plate to beat on the reduced side. -/
abbrev ballot (T : Theatre h U y) (z : ℚ) (o : Ribbon m.outpost S) :=
  plateAt h T.r T.W (fun _ => o) z

abbrev jointBadge (T : Theatre h U y) (z : ℚ) (o : α → Ribbon m.outpost S) :=
  T.ballot z (Finset.univ.sup o)

/-- Split appointments giving joint positivity at this width x. -/
structure Split (T : Theatre h U y) (z : ℚ) (o : α → Ribbon m.outpost S)
    (rate : α → ℚ) (x : Qty) : Prop where
  live (k : α) : ∃ q ∈ Set.Ioo 0 (rate k), XP.Live T.f q x z
  bu (k a) : k ∉ a → OrdLE T.sta x ⊤ (T.ballot z (o k) ⊔ Union.meet a (T.ballot z ∘ o))
  left : OrdLE T.sta x (Union.meet Finset.univ (T.ballot z ∘ o)) (T.jointBadge z o)
  right : OrdLE T.sta x (T.jointBadge z o) (Union.meet Finset.univ (T.ballot z ∘ o))
  shown : Shown h U T.f T.r x (fun _ => Finset.univ.sup o) z

/-- Joint assay at a positive test. -/
structure Festival (z : ℚ) (x : Qty) : Prop where
  live (k : α) : ∃ q ∈ Set.Ioo 0 (rate k), XP.Live T.f q x z
  shown : Shown h U T.f T.r x (fun _ => Finset.univ.sup o) z
  matures {e : T.Exposure} (s : Score e G a z) {c} : s.Earns c →
    ∀ {d} (p : 0 < d) (le : d ≤ T.W),
      T.Matures (Finset.univ.sup o) z x p le (fun n => vacancy s.vigil d (c n))

variable [Serre.Available.{0}]

/-- Joint authenticity: a concert of districts. -/
structure Concert : Prop extends T.Seasoned G where
  pin : Pinned g T.t T.j
  slot : T.f.slots = {T.j}
  spring (k : α) : T.Spring G (a k) (rate k) (o k)
  booth (e : T.Exposure) : Nonempty (Booth e G)
  hits {z : ℚ} : 0 ≤ z → ∀ {e : T.Exposure} (s : Score e G a z), s.Hits
  encore {z x} : 0 ≤ z → T.Split z o rate x → T.Festival G a rate o z x
  festival {z : ℚ} : 0 ≤ z → ∀ᶠ x in Oriel.upper T.f, T.Festival G a rate o z x

variable {T G a rate o} {z : ℚ}

lemma Concert.score (q : T.Concert G a rate o) (e : T.Exposure) (hz : 0 ≤ z) :
    Nonempty (Score e G a z) :=
  let ⟨b⟩ := q.booth e
  ⟨b,fun k => Classical.choice ((q.spring k).terms e hz)⟩

variable {d : ℝ}

/-- A vanishing prescription pinned against the wages
(attestation for one choice of score and pages suffices). -/
def Reads (T : Theatre h U y) (G : Legend.Patch l) (a : α → District g)
    (z : ℚ) (k : Claim h T.r d) : Prop :=
  ∃ (e : T.Exposure) (s : Score e G a z), ∃ c, s.Earns c ∧
    ∀ᶠ x in Oriel.upper T.f,
      Attests h T.r U T.f x (fun n => vacancy s.vigil d (c n)) k

namespace Concert
variable (q : T.Concert G a rate o) (hz : 0 ≤ z)
    (p₀ : 0 < d) (le : d ≤ T.W)
include q hz p₀ le

lemma reads :
    T.Reads G a z (plateAt h T.r d (fun _ => Finset.univ.sup o) z) := by
  obtain ⟨e⟩ := q.exists_exposure
  obtain ⟨s⟩ := q.score e hz
  have paid := (q.hits hz s).earns
  exact ⟨e,s,_,paid,(q.festival hz).mono fun _ f => (f.matures s paid p₀ le).attests⟩

lemma twin {k} (r : T.Reads G a z k) :
    Oriel.Twin T.sta (expand h T.r p₀ le k)
      (plateS h T.r T.W (T.W - d) (fun _ => Finset.univ.sup o) z) := by
  obtain ⟨e,s,c,paid,reads⟩ := r
  have both := ((q.festival hz).and reads).mono fun _ a =>
    (a.1.matures s paid p₀ le).pin k a.2
  exact ⟨both.mono fun _ h => h.1, both.mono fun _ h => h.2⟩

end Concert
end Theatre

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
