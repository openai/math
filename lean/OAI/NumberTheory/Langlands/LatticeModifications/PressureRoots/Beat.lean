module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesRadio
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Honor
import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Price

/-!
# Beating the drum

Warrants in each sheet turn into a beat. Lights on the both-anchored domain,
together with the radio law, give countable detection systems independent
of the sheet. To cover joint domains it's enough to *spread* coverage of
each fee.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Filter Campaign Wall Program

variable {I : Type} {U : UFrame I}

private lemma stretch
    {Z : I → Type}
    {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A] [RankCC A]
    (B : OrderSheet U Z A)
    {R₀ : Roster} {Q : Shape R₀} {O : Layer Q} {M : Farm O}
    {w : Ward M (U.Sky Z)} {D D' : Set (U.Sky Z)}
    (upper : w.Upper B.surface D)
    (ready : w.Ready D') (sub : D ⊆ D')
    (spread : ∀ d a, B.surface.Covers a D (w.fee d) → B.surface.Covers a D' (w.fee d)) :
    w.Upper B.surface D' ∧
      ∀ d, w.tab B.surface D' d = w.tab B.surface D d := by
  have covers (d) := spread d _ (upper.toReady.forms upper.rich d).covers
  have rich : B.surface.Rich D' := OrderSheet.rich_of_covers fun c =>
    ⟨_,(covers (w.const c)).down fun _ h => (ready.fee_const c _ h).ge⟩
  have eq (d) : w.tab B.surface D' d = w.tab B.surface D d :=
    le_antisymm ((ready.forms rich d).le (covers d))
      ((upper.toReady.forms upper.rich d).extend (ready.forms rich d) sub)

  refine ⟨⟨ready, rich, ?_⟩, eq⟩
  intro d e J h h'
  rw [eq, eq]
  exact upper.tail d e h h'

variable [GenericKit.{0}] [Serre.Available.{0}] [U.CI]
    {K : LabelKit} {R : RateAtlas K}
    {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {f : Fleet R p}
    (j : Program f U l y) (valid : j.Valid)

/-- Reduce coverage for price `h` to offers supported on a
countable menu of writable sets of program poses (`Hears`),
independent of the evaluation sequence. Start with countably many
detecting tests on a subdomain `D` where coverage already suffices.
Use the radio law on each test to get such a menu, then take the union. -/
public lemma hears_of_tests (radio : f.Radio.{0} l)
    (hr : j.r.Valid U j.A) (one : ∀ i, j.v.width i = 1)
    (D : Set j.sky) (h : j.sky → ℝ) (ts)
    (ct : Set.Countable ts) (sound : ∀ t ∈ ts, Test.Sound j.v D h t)
    (detect : ∀ e, Detects j.v (sheet valid e).surface D h ts)
    (sub : D ⊆ j.home)
    (spread : ∀ e a, (sheet valid e).surface.Covers a D h →
                    (sheet valid e).surface.Covers a j.home h) :
    ∃ Γ : Set (Set j.Pose), Γ.Countable ∧
      ∀ e, Hears (sheet valid e) Γ j.home h := by
  have width : ∃ δ > 0, ∀ᶠ i in U.f, δ ≤ j.v.width i :=
    ⟨1, zero_lt_one, .of_forall fun i => (one i).ge⟩
  have station (t : ts) :
      ∃ Γ : Set (Set j.Pose), Γ.Countable ∧
        (∀ s ∈ Γ, U.sees s ⊆ t.1.b.sky j.r j.A j.v (t.1.R • 1)) ∧
        ∀ e, (sheet valid e).Broadcasts
          (t.1.b.jobs j.r j.A j.v.width (t.1.R • 1)) t.1.fee Γ := by
    have ht := sound t t.2
    obtain ⟨Γ,ch,le,cast⟩ := radio j.P width hr ht.good ht.staffed ht.wing t.1.fee
    exact ⟨Γ,ch,fun s hs => U.sees_mono (le s hs),
      fun e => cast (fun i => (e i).D) (fun i => (e i).has) (valid e)⟩
  choose Γ ch le cast using station
  have := ct.to_subtype
  refine ⟨_, Set.countable_iUnion ch, fun e => ⟨?_,fun a ha => ?_⟩⟩
  · rintro s hs
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hs
    exact ⟨(cast t e).writes s ht, (le t s ht).trans ((sound t t.2).sub.trans sub)⟩
  apply spread
  refine detect e _ fun t ht =>
    OrderSheet.Clear.covers ((cast ⟨t,ht⟩ e).hears _ fun s hs =>
      ha s (Set.mem_iUnion.mpr ⟨⟨t,ht⟩, hs⟩) _
        (fun _ hx => (sound t ht).supports _ (le ⟨t,ht⟩ s hs hx)))


variable [WarrantLaw.{0,0}] [Nonempty f.Single]
    {B : Type} [Fintype B] [DecidableEq B]
    {Q : Shape (l.roster B)} {C : Scene Q l.field} {O : Layer Q} {M : Farm O}
    {s : Statute M C}
    {w : Watcher j.r.v Q} {hv : w.view.Views j.A.slots} {L}

local notation "W" => s.ward j.r U j.A w hv L
local notation "D" => j.r.Home U j.A

public lemma beat
    (radio : f.Radio.{0} l) (hr : j.r.Valid U j.A) (one : ∀ i, j.v.width i = 1)
    (war : ∀ e, s.Warrant j.r j.A j.v (sheet valid e).surface w hv L)
    (weak : (W).L ∈ M.special.gd.weak)
    (price : (W).σ * (W).C.gross (W).L = j.r.s0.wage j.r.x j.P j.A)
    (sub : D ⊆ j.home)
    (spread : ∀ e d a, (sheet valid e).surface.Covers a D ((W).fee d) →
                    (sheet valid e).surface.Covers a j.home ((W).fee d)) :
    Beat j (W) := by
  have ready : (W).Ready j.home :=
    (war (fun _ => Classical.ofNonempty)).proper.ready (isOpen_iUnion (fun _ => (U.isClopen_sees _).isOpen))
  have hm := w.home _ U _ hv
  have step (e) := stretch (sheet valid e) ((war e).upper hm)
    ready sub (spread e)
  refine ⟨valid, ?_, weak, price, fun d e => (step e).2 d⟩
  refine ⟨ready, fun e => (step e).1, ?_, (W).L, weak, ?_⟩
  · intro d
    obtain ⟨ts,ct,sound,detect⟩ :=
      (WarrantLaw.settle j.r j.A j.v w hv s L).lights _ hm d
    exact hears_of_tests j valid radio hr one _ _ ts ct sound (fun e => detect (war e)) sub
      (fun e => spread e d)
  · rw [sub_self]
    exact M.special.gd.weak.zero_mem

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
