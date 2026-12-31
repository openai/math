module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Reception
import OAI.NumberTheory.Langlands.WireSys.Estimates

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reactor

set_option autoImplicit false
open Legation Dusk Twilight Supply ArithmeticIntersections.Arith FundamentalCurve _root_.Filter Tender

lemma reached_push {C : Ac.{0}} [Tensor C] {M P Q : WireSys C} {w : C}
    (e : P.Emb Q) {r : M.Emb P} {p : P.pred w} (h : Reached r p) :
    Reached (e.comp r) (e p) := by
  obtain ⟨d, a, b, l, g, c, k⟩ := h
  refine ⟨d, e a, e b, e.app_le_app.mpr l, by simpa only [e.rk_app], c, ?_⟩
  simpa only [WireSys.Emb.comp_app, ← e.app_lcyl, ← e.app_rect, ← e.toHom.app_sup,
    rdist, e.gap_app, e.rk_app]

private lemma finite_check {I : Type} (U : UFrame I) [U.CI] {X : I → Type}
    [∀ i, Nonempty (X i)] (q : ∀ i, Query (X i)) (p : ∀ i, X i → Prop)
    (h : ∀ x, Query.Pass U.f q x → ∀ᶠ i in U.f, p i (x i)) :
    ∃ n, ∀ᶠ i in U.f, ∀ x, (∀ m < n, q i m x) → p i x := by
  by_contra! H
  let q' (i) (m) (x : X i) := q i m x ∧ ¬ p i x
  have can : Query.Possible U.f q' := by
    intro n
    filter_upwards [H n]
    rintro i ⟨x, hx, bad⟩
    exact ⟨x, fun m hm => ⟨hx m hm, bad⟩⟩
  obtain ⟨_, hk⟩ := UFrame.CI.exists_tendsto U
  have f := can.pass hk
  have g := h _ (fun n => (f n).mono fun _ hi => hi.1)
  obtain ⟨_, good, _, bad⟩ := (g.and (f 0)).exists
  exact bad good

lemma reached_close {C : Ac.{0}} [Tensor C] {M R : WireSys C} {w : C}
    (r : M.Emb R) (p : R.pred w) (y : M.pred w)
    (h : rdist p (r y) ≤ 1 / 100 * rk p) :
    Reached r p := by
  refine ⟨tUnit C, ⊥, ⊤, bot_le, by simp, M.ten.cyl _ y, ?_⟩
  rw [rdist_comm]
  simpa [rdist, R.gap_cyl] using h

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws] {D I : Type}

omit [VelocityKit] [T.ProductLaws] in
lemma fixed_gal : Fixed (gal W T) := by
  intro k hk
  exact fixed_large (gal W T) k ⟨hk, hk⟩

/-- Reference measurement for a roster and an assay.
One family of cuts at Gal level; wins for every donor (separately). -/
structure Reference (a : Watch W T) (d : D → Entry W T)
    (s : Style S) (f : Face) (x : Col → S.clock.Color)
    (U : UFrame I) (A : Badges) (z : I → Badge → ℕ) where
  cut : Bid S (B := W.bg) (fun _ => (gal W T).unary) (lot A z)
  rate : Rate U f A z
  wins (i : D) : (row a (gal W T) (d i) s x).Wins U A z cut

variable {a : Watch W T} {d : D → Entry W T}
  {s : Style S} {f : Face} {x : Col → S.clock.Color}
  {U : UFrame I} {A : Badges} {z : I → Badge → ℕ}

lemma Live.reference (h : Live a)
    (ready : ∀ i, s.Ready (d i).l)
    (short : ∀ i, s.Short (d i).o.p f x)
    (r : Rate U f A z) :
    Nonempty (Reference a d s f x U A z) := by
  obtain ⟨cut, wins⟩ := h.hydra _ fixed_gal d s f x ready short U A z r
  exact ⟨⟨cut, r, wins⟩⟩

variable (ref : Reference a d s f x U A z)

/-- Compare in the ambient tower wire system. -/
def Reference.Matched (M : T.Lock) : Prop :=
  ∃ᶠ i in U.f, Reached M.unarySub.incl ((gal W T).unarySub.incl (ref.cut i))

lemma Reference.matched_gal : ref.Matched (gal W T) :=
  (Eventually.of_forall fun _ => Reached.literal _ _).frequently

lemma Reference.sample {M : T.Lock} (h : ref.Matched M) (i : D) :
    Sample (row a M (d i) s x) f := by
  let p := fun j => (row a (gal W T) (d i) s x).turn (ref.cut j)
  refine ⟨I, U, A, z, ref.rate, p, ref.wins i, h.mono fun _ hj => ?_⟩
  exact reached_push (a.sheet (d i).donor).still hj

/-- A sufficient condition based on a fixed finite number of test tiers. -/
lemma Reference.matched_of_tests (on : Live a) (i : D)
    (ready : s.Ready (d i).l) (short : s.Short (d i).o.p f x) :
    ∃ n, ∀ M : T.Lock,
      (∃ᶠ j in U.f, ∃ y, ∀ m < n, (row a M (d i) s x).toll (lot A z j) m y) →
      ref.Matched M := by
  have ne : A.slots.Nonempty := Finset.card_pos.mp (by rw [ref.rate.single]; decide)
  obtain ⟨b, hb⟩ := Finset.image_nonempty.mp ne
  have : U.CI := (ref.rate.flight.big b hb).ci
  let test : Legation.Row S (B := W.bg) T.unary :=
    { row a (gal W T) (d i) s x with turn := (a.sheet (d i).donor).still }
  have backs : test.Backs f :=
    let h := on.backs (gal W T) (d i) s f x ready short
    ⟨h.income, h.fits⟩
  let p j := (gal W T).unarySub.incl (ref.cut j)
  have good : test.Wins U A z p := ref.wins i
  obtain ⟨n, hn⟩ := finite_check U (fun j => test.toll (lot A z j))
    (fun j y => rdist (p j) y ≤ 1 / 100 * rk (p j))
    (fun _ h => (backs.near ref.rate good h).small (by norm_num))
  refine ⟨n, fun M h => (h.and_eventually hn).mono ?_⟩
  rintro j ⟨⟨y, hy⟩, close⟩
  exact reached_close _ _ y (close _ hy)

end OAI.NumberTheory.Langlands.LatticeModifications.Reactor
