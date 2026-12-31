module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.DishAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Flux
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PeerRead.Bifog

/-!
# Serving a dish through the same wheel

We want a paid prism on both narrow t and wide u for a face inclusion.
Use **one** wheel at axes spanning the narrow palette, paying also
in the wide prism with its margins. Use u's pitch on the narrow palette:
that forge backs u there and on wide with literally same buttons by
choice of axis widths.

On narrow, t and u pricing echo each other on ordinary peers. Thus that
same u forge also backs **t** on narrow, not by asserting equal
policies but through candle tests on that forge's chip-pressed columns.
All we will need of arbitrary signed readings later is supplied by
the ordinary kiosk; here we transport ordinary peer tests directly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen

open Supply PIT Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I}
  {F G : Face} {a : ℚ} {m : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t u : Narrow x} {σ : Type}

lemma enlarge (sub : F ⊆ G) (slots : F.slots = G.slots)
    {w y} (h : Live F a w y) : Live G a w y where
  white := {
    supports := fun i hi => h.white.supports i (fun e => hi (sub e))
    nonneg := h.white.nonneg
    positive := by rw [← slots]; exact h.white.positive
  }
  nonneg := h.nonneg
  le := by
    have : cap F a w = cap G a w := congrArg (a * ·)
      (Finset.sum_subset sub (fun i _ hi => h.white.supports i hi))
    rw [← this]
    exact h.le

open Forge in
private lemma capsule_dye {N : Ac.{0}} [Tensor N] {r : Graded N Grade} {n} {β : Type}
    (c : Capsule r n β) :
    c.dye (pasteDye r r) = c := by
  have e {A} (v : r.Mover A) : (pasteDye r r).spark v = v :=
    (spark_unique (paste_spark v rfl)).symm
  simp only [Capsule.dye, e]

private lemma agrees (ht : t.Backed U F a m b s)
    (mid : u.Backed U F a m b s) (echo : DishEcho t u U F a m)
    (w y) (h : Live F a w y) (c : Bool) :
    PeerRead.Agree (m.station U F) w ((u.duo F a m).cut y c) ((t.duo F a m).cut y c) := by
  cases c
  · exact (echo w y h).symm
  · have e : (t.duo F a m).lo y = (u.duo F a m).lo y :=
      (ht.choose_spec.lit.pledge.flat.low y).trans (mid.choose_spec.lit.pledge.flat.low y).symm
    change PeerRead.Agree _ _ _ ((t.duo F a m).lo y)
    rw [e]
    have k := mid.choose_spec.lit.pledge.rates.anti h h
      (by change 0 ≤ y - y; simp) true
    exact ⟨k,k⟩

variable [Serre.Available.{0}] [Service]
  (ht : t.Backed U F a m b s) (mid : u.Backed U F a m b s)
  (echo : DishEcho t u U F a m)
include ht mid echo

private lemma shared {w c} (h : Live F a w c) :
    (u.axis F m s w c).Backs (pace w c) (t.decree U F a m) := by
  refine Torches.backs (chandler_axis h) ?_
  intro R r
  obtain ⟨n,hn,hc⟩ := mid.choose_spec.candles mid.life.peer h R r
  refine ⟨n,hn,?_⟩
  intro k big slow y hy Y E f setup pr
  obtain ⟨q,tick⟩ := hc k big slow y hy f setup pr
  refine ⟨q, (ht.life.peer.runs f setup q).mpr ?_⟩
  exact PeerRead.one (d' := t.duo F a m) (fun i => (mid.choose_spec.aboard.furnished i).toGood)
    mid.choose_spec.aboard.toAdjusted (fun _ => rfl) setup q
    mid.choose_spec.lit.pledge.rates rfl (agrees ht mid echo)
    ((mid.life.peer.runs f setup q).mp tick)

open Forge

theorem wheel [Countable σ]
    (hu : u.Backed U G a m b s) (sub : F ⊆ G) (slots : F.slots = G.slots)
    {f : σ → Fee} (live : ∀ i, (f i).Live F a) :
    ∃ z : u.Wheel F m s f, t.Paid U F a f z ∧ u.Paid U G a f z := by
  let p := u.works F m s ∘ f
  have a' : Factory p (t.decree U F a m) (dial f) :=
    ⟨fun _ => mid.choose_spec.stocks _ _, fun i => shared ht mid echo (live i)⟩
  let M := x.machine m
  let q : Revisions p M.R := fun i => (p i).allow
  have bb (i) : (redo p q i).Backs (dial f i) (u.decree U G a m) := by
    change (p i).Backs _ _
    have e : p i = u.works G m s (f i) := by
      dsimp [p, Torches.works, Torches.axis, Face.light]
      rw [slots]
    rw [e]
    exact hu.choose_spec.backs hu.life.peer (enlarge sub slots (live i))
  obtain ⟨z,v,r⟩ := a'.pair (f := pastels M M.R) ht.basic bb (fun i => by
    refine ⟨rfl, .of_forall (fun _ => le_rfl), sub, fun _ => slots,
      .of_forall (fun _ => Set.Subset.rfl), ?_⟩
    exact .of_forall fun _ _ _ _ _ v h => by
      change (p i).Valid _ _ _ _ ((pasteDye _ _).spark v)
      rw [← spark_unique (paste_spark v rfl)]
      exact h)
  refine ⟨z,v,?_⟩
  have e : z.dye (pastels M M.R) q = z :=
    funext fun _ => funext fun _ => capsule_dye _
  rwa [e] at r

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen
