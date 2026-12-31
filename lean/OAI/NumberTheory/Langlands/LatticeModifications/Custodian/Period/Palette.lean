module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Wash
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Readings
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Shelving

/-!
# Steady bids and yearly wash
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}

namespace Period
variable {s : Station I} {h : Holders p} {O : Orchard σ} {q : Period s h O}
variable {A B C : I → Tokens} {x : Qty} {m : I → Marker}

lemma ord_steady (e : OrdMark s x A m) : Steady s A where
  toPlainPage := PlainPage.ofOrd e
  attained := Station.attained_near e.width

lemma post_steady (e : q.annual.Post 0 A m) : Steady s A := by
  obtain ⟨_, he⟩ := e.mark; exact ord_steady he

lemma step_steady (q : Period s h O) (w : s.F.White x) (e : Steps s x A) :
    Steady s A ∧ q.z A = q.paint (s.here x) := by
  have page := PlainPage.ofSteps w e
  have a : s.Attained (fun i => (A i).width) (s.here x) :=
    ⟨page.supports, tendsto_const_nhds.congr' (e.width.mono fun _ h => congrArg _ h.symm)⟩
  exact ⟨⟨page, a.temper_eq.symm ▸ a⟩, congrArg _ a.temper_eq⟩

/-- Loose period with a choice of varying palette. -/
structure Palette (q : Period s h O) where
  loose : q.Loose
  d : ℝ → ℝ
  wash : I → Badges → σ → ℝ
  trusts : ∀ᶠ t in s.U.f, (q.wallet t).Trusted O (holders h) d (wash t) (q.ok t) (q.lag t)
  color {A : _} : Steady s A → Tendsto (fun t => wash t (A t).pay) s.U.f (𝓝 (q.z A))

lemma Loose.palette (L : q.Loose) : Nonempty (Palette q) := by
  obtain ⟨d, wash, trusted, color⟩ := L.varying
  exact ⟨L, d, wash, trusted, fun {A} => color A⟩

lemma Good.palette (G : q.Good) : ∃ P : Palette q, P.wash = fun _ => q.pigment := by
  obtain ⟨d, trusted⟩ := G.trusted
  have color : ∀ A, Steady s A → Tendsto (fun t => q.pigment (A t).pay) s.U.f (𝓝 (q.z A)) :=
    fun _ e => q.paint.continuous_on_pi.continuousAt.tendsto.comp
      (G.printing.claims.width e.toPlainPage e.attained.tendsto)
  have L : q.Loose := {G with varying := ⟨d, _, trusted, color⟩}
  exact ⟨⟨L, d, _, trusted, fun {A} => color A⟩, rfl⟩

abbrev till (q : Period s h O) (A : I → Tokens) (t : I) :=
  q.wallet t (A t).pay

namespace Palette
variable (P : Palette q)
include P

lemma ok (a : PlainPage s A) : ∀ᶠ t in s.U.f, q.ok t (A t).pay :=
  P.loose.printing.print_OK a

abbrev swatch (A : I → Tokens) (t : I) := P.wash t (A t).pay

lemma promise (a : PlainPage s A) :
    ∀ᶠ t in s.U.f, (q.till A t).Promising O (holders h) (P.swatch A t) :=
  (P.trusts.and (P.ok a)).mono fun _ e => e.1.promising e.2

lemma deep (a : PlainPage s A) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ t in s.U.f, (q.till A t).crate.Deep r :=
  ((P.loose.imprint.deep r hr).and (P.ok a)).mono fun _ e => e.1 _ e.2

lemma room (a : PlainPage s A) {b} (hb : O.Valid b) :
    ∀ᶠ t in s.U.f, (q.till A t).crate.Room b := by
  obtain ⟨r, _, k⟩ := P.loose.sound.bounded hb.mem
  exact (P.deep a (le_max_left 0 r)).mono fun _ d =>
    ⟨hb.nonneg P.loose.debit, _, d, fun i => (k i).trans (le_max_right ..)⟩

lemma Wpos : 0 < q.W := P.loose.imprint.pos

lemma setup : q.calendar.Setup where
  sound := P.loose.sound
  window := P.Wpos
  area := .of_forall fun _ => one_pos
  year := q.D.epoch.eventually_iff
  sleeve := P.loose.sleeve

lemma sync (a : PlainPage s A) (b : O.Fee) :
    ∀ᶠ t in s.U.f,
      q.calendar.Shows 0 A b t (q.booklet.sticker (q.year t) (A t).pay b) := by
  filter_upwards [P.loose.printing.pageReads a, q.D.epoch.fixed] with t rt fix
  exact q.booklet.pin_sync rt fix (.of_forall fun _ => rfl)

lemma tune (a : PlainPage s A) :
    ∀ᶠ t in s.U.f, q.calendar.InTune A t := by
  filter_upwards [P.loose.printing.pageReads a] with t rt
  filter_upwards [rt.paid] with i eq
  change (q.booklet.page (A i).pay i).stall.cash = _ * 1
  rw [eq, mul_one]; rfl

lemma sizes (a : PlainPage s A) :
    ∀ᶠ t in s.U.f, ∀ᶠ i in (q.year t).f,
      ((q.till A t).acct i).stall.width * q.W = (h i).width ∧
      ((q.till A t).acct i).stall.unit = (q.c i).unit (A t).pay :=
  (P.loose.imprint.alignment.and (P.ok a)).mono fun _ e => (e.1 _ e.2).2.2

lemma bid (a : PlainPage s A) : q.calendar.Bid 0 A where
  reads := P.loose.printing.pageReads a
  tune := P.tune a
  fiscal := (P.promise a).mono fun _ h => ⟨_, h.fiscal⟩
  width := (P.sizes a).mono fun _ h => h.mono fun _ => And.left
  deep := P.deep a P.Wpos.le
  room _ hb := (P.room a hb).and (P.room a (hb.shift P.loose.sound P.Wpos.le))
  sal b _ := (q.booklet.pin_sal q.year (fun _ => b) s.U).mono fun i hi => hi (A i)
  full b hb := by
    filter_upwards [P.sync a b, P.promise a, P.room a hb] with t e p d
    exact ⟨_, e, p.tag d⟩
  shift _ _ := .of_forall fun _ => le_rfl
  cover _ _ _ _ _ cov := .of_forall fun _ => cov

lemma pledged (a : q.annual.Post 0 A m) : q.calendar.Pledged A m := by
  obtain ⟨_, w⟩ := a.mark
  have b := PlainPage.ofOrd w
  apply q.D.epoch.eventually_iff.mpr
  filter_upwards [P.tune b, P.loose.printing.pageReads b, P.sizes b,
    q.D.epoch.eventually_iff.mp (P.loose.printing.claims.rate w)] with t e r f k
  filter_upwards [e, r.paid, f, k] with i unit tag sz rate
  refine unit.trans ?_
  change ((q.till A t).acct i).stall.width * ((q.till A t).acct i).stall.unit * 1 =
    _ * ((h i).width / q.W) * ((p i).factor / (p i).factor)
  rw [tag] at rate
  rw [sz.2, rate, div_self (p i).pos.ne', ← sz.1,
    mul_div_cancel_right₀ _ P.Wpos.ne', mul_comm _ (s.unit m i)]

lemma joint (a : q.annual.Post 0 A m) (b : PlainPage s B) (c : q.annual.Post 0 C m)
    (f : Annual.Later s A B C m) : q.Joint A B C where
  left := (post_steady a).toPlainPage
  right := b
  product := (post_steady c).toPlainPage
  cat := (f.1.disj.and f.2).mono fun _ p => ⟨p.1, p.2.symm⟩
  lag := by
    obtain ⟨_, w⟩ := a.mark
    exact P.loose.printing.claims.slow w b f.1

lemma deal (e : q.Joint A B C) :
    ∀ᶠ t in s.U.f, (q.till A t).Deal O (q.till B t) (q.till C t)
      (holders h) P.d (P.swatch A t) (P.swatch B t) (q.calendar.mul A B C t) := by
  filter_upwards [P.trusts, P.ok e.left, P.ok e.right, P.ok e.product, e.cat, e.lag]
    with t g a b c cat lag
  exact g.deal a b c cat.pay lag

lemma matched (e : q.Joint A B C) :
    q.calendar.Matched 0 A 0 B C where
  reads := P.loose.printing.reads_mul e.left e.right e.product e.cat
  blend := (P.deal e).mono fun _ d => d.blend
  add _ _ _ _ := .of_forall fun _ => rfl

lemma par (e : q.Joint A B C) : Par (q.coin A) (q.coin C) := by
  apply q.D.epoch.eventually_iff.mpr
  filter_upwards [P.tune e.left, P.tune e.product, P.deal e] with t a b d
  filter_upwards [a, b, d.par] with i x y eq
  exact x.trans ((congrArg (· * q.calendar.area t) eq).trans y.symm)

lemma gross (a : Steady s A) : Tendsto (fun t => O.gross (P.swatch A t)) s.U.f
    (𝓝 (O.gross (q.z A))) :=
  P.loose.sound.gross_continuous.continuousAt.tendsto.comp (P.color a)

lemma charge (z : Steady s A) {a} (ha : O.Valid a) {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun t => q.calendar.gain 0 A a (addC a w) t / q.calendar.area t)
      s.U.f (𝓝 (w * O.gross (q.z A))) := by
  have b := z.toPlainPage
  apply ((P.gross z).const_mul w).congr'
  filter_upwards [P.room b (ha.shift P.loose.sound hw), P.deep b hw, P.promise b]
    with t r d g
  change _ = (q.till A t).gain a (addC a w) / 1
  rw [div_one, g.fiscal.gain_shift (ha.nonneg P.loose.debit) d r]

lemma drip (z : Steady s A) : q.calendar.Dribble 0 A := by
  intro a b r ha hb le leak ε hε
  have h := z.toPlainPage
  filter_upwards [P.promise h, P.room h ha, P.room h hb, (P.color z).eventually leak]
    with t g s' u l
  change (q.till A t).gain a b ≤ (r+ε) * 1
  rw [mul_one]
  exact (g.leak s' u ha hb le l).trans (le_add_of_nonneg_right hε.le)

lemma reliable : q.calendar.Reliable where
  toSetup := P.setup
  post {k A m} a := by
    cases k
    have z := post_steady (q := q) a
    exact ⟨P.bid z.toPlainPage, P.pledged a, fun _ h _ hw => P.charge z h.valid hw.le, P.drip z⟩
  matched {k j A m B n C} a b c f := by
    cases k; cases j
    exact P.matched (P.joint a (post_steady (q := q) b).toPlainPage c f)

end Palette
end Period

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
