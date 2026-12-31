module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Jitter
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Pilot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Untie
import OAI.NumberTheory.Langlands.AcBasic

/-! From Jitter along a filter to the extension of a seed-based arrow to every fresh annual actor isomorphism. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue
open scoped Ac
open DG Filter Bench Thread

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {F : Folio M D ι}
variable {L : Lab ι} {m : Seal.Mode} [Serre.Available.{0}]
  {A : Ac.{0}} [Tensor A] {q : F.Prompt L m A} {e : ActionA (F.V L m) A} {b : q.Cue e}


omit [Serre.Available] in
private lemma tails_exists (s : Store.{0}) {p : s.Region → Prop} (h : ∀ᶠ r in s.tails, p r) : ∃ r, p r := h.exists

theorem Jitter.flicker (h : b.Jitter) (x : F.seeds.Obj) {Z : F.V L m} (t : Mor (F.X L m x) Z) (a d : A) :
    ∃ r, F.room.Tiny r ∧
      ∀ w : IsoA (q.c.F a) (q.c.F d),
        q.c.vault.holds (F.base \ r) w.hom ∧ q.c.vault.holds (F.base \ r) w.inv →
        ∃ (u : IsoA (e (F.X L m x) a) (e (F.X L m x) d))
          (v : IsoA (e Z a) (e Z d)), b.Sees x w.hom u.hom ∧
          e.map t (aid a) ≫ₐ v.hom = u.hom ≫ₐ e.map t (aid d) := by
  by_contra! bad
  have : Nonempty (IsoA (q.c.F a) (q.c.F d)) := ⟨(bad (⊥ : F.room.Region) F.room.tiny_bot).choose⟩
  choose! w hw using bad
  obtain ⟨u, nat, sees⟩ := h w (F.room.eventually_tiny.mono fun r hr => (hw r hr).1)
  obtain ⟨r, hr, hx, ht⟩ := tails_exists F.room (F.room.eventually_tiny.and ((sees x).and (nat t)))
  exact (hw r hr).2 _ _ hx ht


private lemma render_cancel (p : b.Plays) (a d : F.thread)
    (f : Arr a d) (g : Arr d a) (h : ∀ᶠ i in F.U.f, f i ≫ₐ g i = aid _) :
    q.c.renderArr f ≫ₐ q.c.renderArr g = aid _ := by
  have c := p.good.clear
  have e : ∀ᶠ i in F.U.f, thenDo f g i = Thread.wire (aid a) i :=
    h.mono fun i hi => hi.trans ((M.bench i).F.map_aid _).symm
  have s := c.same e
  rw [c.seq, c.passive, AF.map_aid, AF.map_aid] at s
  exact s

abbrev shove (x : F.seeds.Obj) {Z : F.V L m} (t : Mor (F.X L m x) Z) (a : F.thread) (b : q.Cue e) :
    Mor (F.X L m (F.plus x a)) (e Z (q.c.via a)) :=
  (b.sit x a).inv ≫ₐ e.map t (aid _)


theorem Jitter.fresh [Rollout.Tools] (j : b.Jitter) (p : b.Plays)
    (x : F.seeds.Obj) (live : ∀ᶠ z in F.studio.test.high, F.roll.live x z)
    {Z : F.V L m} (t : Mor (F.X L m x) Z) (a d : F.thread) :
    ∃ r : Region M, (∀ᶠ i in F.U.f, (M.bench i).S.Tiny (r i)) ∧
      ∀ (f : Arr a d) (g : Arr d a),
        Supported (fun i => F.hedge.region i \ r i) f →
        Supported (fun i => F.hedge.region i \ r i) g →
        (∀ᶠ i in F.U.f, f i ≫ₐ g i = aid _ ∧ g i ≫ₐ f i = aid _) →
        ∀ hf, ∃ v : IsoA (e Z (q.c.via a)) (e Z (q.c.via d)),
          b.shove x t a ≫ₐ v.hom = F.line L m (p.op.clear.load x a d f hf) ≫ₐ b.shove x t d := by
  obtain ⟨r, hr, h⟩ := j.flicker x t (q.c.via a) (q.c.via d)
  obtain ⟨r, rfl⟩ := F.U.cls_surjective (X := fun i => (M.bench i).S.Region) r
  refine ⟨r, (F.U.pred_cls ..).mp hr, ?_⟩
  intro f g sf sg e hf
  let w : IsoA (q.c.F (q.c.via a)) (q.c.F (q.c.via d)) :=
    ⟨_, _, render_cancel p a d f g (e.mono fun _ h => h.1),
      render_cancel p d a g f (e.mono fun _ h => h.2)⟩
  have s : F.base \ F.U.cls r = F.U.cls (fun i => F.hedge.region i \ r i) :=
    F.U.cls_sdiff ..
  obtain ⟨u, v, sees, nat⟩ := h w (by
    rw [s]
    exact ⟨p.good.clear.holds sf, p.good.clear.holds sg⟩)
  have eq := p.sit_load x f hf sees live
  refine ⟨v, ?_⟩
  unfold shove
  rw [Mor.seq_assoc, nat]
  have step := congrArg (fun k => (b.sit x a).inv ≫ₐ k ≫ₐ (b.sit x d).inv) eq
  dsimp at step
  rw [Mor.seq_assoc, Mor.seq_assoc, (b.sit x d).hom_inv, Mor.seq_aid, raₐ% (b.sit x a).inv_hom] at step
  rw [raₐ% step]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue
end
end

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue
open scoped Ac
open DG Filter Bench Thread

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {F : Folio M D ι}
variable {L : Lab ι} {m : Seal.Mode} [Serre.Available.{0}]
  {A : Ac.{0}} [Tensor A] {q : F.Prompt L m A} {e : ActionA (F.V L m) A} {b : q.Cue e}


private def rest (e : ActionA (F.V L m) A) (q : F.Prompt L m A) (Z) :
    IsoA (e Z (q.c.via (tUnit _))) Z :=
  (e.iso (.refl Z) q.c.via.unit.symm).trans (e.unit Z)

private lemma rest_nat {X Z} (t : Mor X Z) :
    e.map t (aid _) ≫ₐ (rest e q Z).hom =
      (rest e q X).hom ≫ₐ t := by
  change e.map t (aid _) ≫ₐ e.map (aid _) _ ≫ₐ _ =
    (e.map (aid _) _ ≫ₐ _) ≫ₐ _
  rw [Mor.seq_assoc (e.map (aid _) _), ← e.unit_nat, ← Mor.seq_assoc, ← e.map_seq,
    ← Mor.seq_assoc (e.map (aid _) _), ← e.map_seq,
    Mor.seq_aid, Mor.aid_seq, Mor.seq_aid, Mor.aid_seq]

variable [Rollout.Tools] (h : b.Plays)

private lemma rest_gen (x : F.seeds.Obj)
    (live : ∀ᶠ p in F.studio.test.high, F.roll.live x p) :
    (b.sit x _).inv ≫ₐ (rest e q (F.X L m x)).hom = F.line L m (h.op.release x) := by
  change _ ≫ₐ e.map (aid _) q.c.via.unit.inv ≫ₐ (e.unit _).hom = _
  rw [← h.sit_unit x live, ← Mor.seq_assoc (e.map _ _), ← e.map_seq,
    Mor.aid_seq, IsoA.inv_hom, e.map_aid, Mor.aid_seq, raₐ% IsoA.inv_hom]

theorem Jitter.rest (j : b.Jitter)
    (x : F.seeds.Obj) (live : ∀ᶠ p in F.studio.test.high, F.roll.live x p)
    {Z} (t : Mor (F.X L m x) Z) (V : F.thread) :
    ∃ r : Region M, (∀ᶠ i in F.U.f, (M.bench i).S.Tiny (r i)) ∧
      ∀ (f : Arr V (tUnit _)) (g : Arr (tUnit _) V),
        Supported (fun i => F.hedge.region i \ r i) f →
        Supported (fun i => F.hedge.region i \ r i) g →
        (∀ᶠ i in F.U.f, f i ≫ₐ g i = aid _ ∧ g i ≫ₐ f i = aid _) →
        ∀ hf, ∃ u : IsoA (e Z (q.c.via V)) Z,
          b.shove x t V ≫ₐ u.hom =
            F.line L m (h.op.clear.load x V (tUnit _) f hf) ≫ₐ
              F.line L m (h.op.release x) ≫ₐ t := by
  obtain ⟨r, hr, a⟩ := j.fresh h x live t V (tUnit _)
  refine ⟨r, hr, fun f g sf sg i hf => ?_⟩
  obtain ⟨v, hv⟩ := a f g sf sg i hf
  refine ⟨v.trans (Cue.rest e q Z), ?_⟩
  change _ ≫ₐ v.hom ≫ₐ (Cue.rest e q Z).hom = _
  rw [← Mor.seq_assoc, hv, Mor.seq_assoc, shove, Mor.seq_assoc, rest_nat,
    raₐ% rest_gen h x live]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue
end
end
