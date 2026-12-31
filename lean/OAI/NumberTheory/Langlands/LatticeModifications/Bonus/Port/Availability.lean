module

public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Epoch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastVenue
import OAI.NumberTheory.Langlands.LatticeModifications.Calendar.Kindle
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stairwell
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestWidths

/-!
# Choosing widths, even with temporary markers

Includes availability through the Last trim, both seed side and tester
side. A ready trial has two uses:
* `ctx`, with temporary normalized stamp (see `TestCase.Ready.context`);
* `caster`, without the normalization auxiliary — a marked word in
  inventory, eligible like other words (can include signed tokens).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open Emission Supply PIT Touchdown FullTest Filter

-- Limit cost of defeq on projections
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Port K T) {p : P.x.Buttons} {s : ℕ → ℕ} {d : Deck P.U}

structure Temporary (d : Deck P.U) (w : Qty) (A : ℕ → I → Tokens) (r : Roles I)
    (t : TestCase P.M Idle) : Prop where
  ready : t.Ready P.H.st r
  tag : t.caster.tag = ⟨w, fun _ => w, 0⟩
  paid : Last d t.caster.text
  after (n : ℕ) : P.H.st.Before (A n) t.caster.text
  visit (n : ℕ) : t.ctx.Use P.H.st (A n)
  below : P.H.st.Before t.caster.text P.bill.stamp.text

variable (a : P.x.Age P.U p s d P.F P.m)
  {w : Qty} (hw : P.F.supports w) {A : ℕ → I → Tokens}
  (ha : ∀ n, ∃ R, Usage P.U P.H.st.K P.F R (A n))

include a hw ha

theorem temporary {r} (hr : HasRole P.U r) : ∃ t, Temporary P d w A r t := by
  have l := last_leads a.decks
  obtain ⟨b, j, h⟩ := Calendar.kindle l (lithe_card _) hr a.decks.wellStocked.inflating
    (fun n => (ha n).choose_spec.valid)
    (fun n => (ha n).choose_spec.spare.batchSpare)
  obtain ⟨wood, h⟩ := h P.H.st.batch
  -- Signed word of prescribed width, and a marker from that supply.
  obtain ⟨B, pre, e⟩ := wood.signed (Wallet.const l.1 hw)
  let m := Calendar.signal P.F d.last.lane (fun i => b i + P.H.st.batch) j
  have me : ∀ᶠ i in P.U.f, (m i).For P.F ∧ P.H.st.Gate (m i) :=
    .of_forall fun _ => ⟨Lane.marker_for .., fun _ => Nat.le_add_left ..⟩
  obtain ⟨⟨m', X⟩, st, eq⟩ := Stair.stamped (s := P.H.st) P.M m wood.marker.usage me
  change m' = m at eq
  subst m'
  let t : TestCase P.M Idle := ⟨⟨m, X⟩, ⟨B, ⟨w, fun _ => w, 0⟩⟩⟩
  have rt : t.Ready P.H.st r :=
    ⟨st, wood.marker.usage,
      ⟨⟨.const hw, e.mono fun _ y => y.2.2.1⟩, pre.usage⟩, e.mono fun _ y => y.2.2.2⟩

  have later n : P.H.st.Before (A n) t.stamp.text :=
    ((h n).and wood.marker.sub).mono fun _ y => y.1.2.mono (by rfl) y.2
  have later' n : P.H.st.Before (A n) B :=
    ((h n).and pre.sub).mono fun _ y => y.1.2.mono (by rfl) y.2
  refine ⟨t, rt, rfl, wood.marker.budget.union pre.budget, ?_, ?_, ?_⟩
  · intro n
    exact (Eventually.and (later n) (later' n)).mono fun _ y => y.1.union_right y.2
  · intro n
    refine ⟨?_, later n⟩
    rw [show t.ctx.pre.box.use = B from Term.sheet_use _]
    exact Eventually.mono (later' n) fun _ y => y.disjoint.symm
  · have u := rt.caster.usage
    exact (a.scenery.final a.decks).2 _ u.toAllowed u.spare

theorem temporary_seed :
    ∃ t, Temporary P d w A P.H.roles t ∧
      ∃ v : P.seed.Obj, v.val = (Aglet.mk t.caster.text w).root P.M := by
  obtain ⟨t, h⟩ := P.temporary a hw ha a.scenery.rolesSeed.has
  have r := h.ready.caster
  refine ⟨t, h, ⟨_, Hedge.Ready.root ⟨r.usage, ?_⟩⟩, rfl⟩
  have k := r.approaches.congr (Eventually.mono r.width fun _ y => y.symm)
  rw [h.tag] at k
  exact k

theorem temporary_tester :
    ∃ t, Temporary P d w A P.bill.edict.roles t ∧
      (∃ x : P.bill.test.Packet, x.val = t.caster.sheet P.M) ∧
      ∃ y : (stock P (Last d)).test.Packet, y.val = t.caster.sheet P.M := by
  obtain ⟨t, h⟩ := P.temporary a hw ha a.scenery.rolesTest.has
  have r := h.ready.caster.packParcel (M := P.M)
  refine ⟨t, h, ⟨⟨_, P.bill.edict.ok_iff.mpr r⟩, rfl⟩, ⟨_, .ofParcel r, ?_⟩, rfl⟩
  rw [Term.sheet_use]
  exact h.paid

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
