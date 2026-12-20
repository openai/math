module

public import OAI.NumberTheory.RankCircuits.Frost.Mark
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Desk
public import OAI.NumberTheory.RankCircuits.Flow.Marginal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Flow (Deck Packet Ctx)

structure Sprig {F : Flow} (x y : Deck F A) : Prop where
  under : x.Under y
  ent : x.ent = y.ent

variable [Grading P]

lemma sprig_merge {c : Ctx P.flow} {x : Desk P c.Ω} (h : Merge c x)
    (f : c.Ω → A) (s : c.I → ℝ) :
    Sprig (Deck.mk x.ctx 0 f) (Deck.mk c s f) where
  under := (Deck.under_mk ..).mpr (h.dom _)
  ent := by rw [Deck.ent_mk, Deck.ent_mk]; exact h.H _

/-- Pack one signal, preserving entropy. -/
def clasp (x : Desk P α) (f : α → A) : Packet P.flow A :=
  ⟨(Grading.image x f).choose.bundle,Subtype.val,Subtype.val_injective⟩

namespace clasp
variable (x : Desk P α) (f : α → A)

lemma ht : (clasp x f).desk.2.ht ≤ x.ht :=
  (Grading.image x f).choose_spec.ht

lemma ent : (clasp x f).deck.ent = x.H f :=
  (clasp x f).ent_deck.trans (Grading.image x f).choose_spec.e

lemma carries : x.Carries f (clasp x f).desk.2 (clasp x f).signal :=
  (Grading.image x f).choose_spec.carry

lemma sprig : Sprig (clasp x f).deck (Deck.mk x.ctx 0 f) where
  under := (Deck.under_mk ..).mpr (Grading.image x f).choose_spec.dom
  ent := by rw [ent, Deck.ent_mk]

end clasp

variable (p : Packet P.flow A) (q : Packet P.flow B)

/-- Independent merge of two packets. -/
def meld : Packet P.flow (A × B) where
  desk := (p.desk.2.pair q.desk.2).bundle
  signal a := (p.signal a.1, q.signal a.2)
  inj _ _ h := Prod.ext (p.inj (congrArg Prod.fst h)) (q.inj (congrArg Prod.snd h))

lemma sprig_meld : Sprig (meld p q).deck (p.deck.prod q.deck) :=
  sprig_merge (p.desk.2.merge_pair _) _ _

variable [AddCommGroup A] [AddCommGroup B]

lemma meld_left (m : Mark P A) (h : m.accepts p) :
    (m.pull (.fst ..)).accepts (meld p q) :=
  m.carry h ((p.desk.2.carry_fst _).comp p.signal)

lemma meld_right (m : Mark P B) (h : m.accepts q) :
    (m.pull (.snd ..)).accepts (meld p q) :=
  m.carry h ((p.desk.2.carry_snd _).comp q.signal)

/-- Pack a linear image. -/
def route (f : A →+ B) : Packet P.flow B :=
  clasp p.desk.2 (f ∘ p.signal)

lemma sprig_route (f : A →+ B) :
    Sprig (route p f).deck (p.deck.map f) :=
  clasp.sprig ..

lemma route_mark (f : A →+ B) (m : Mark P B) (h : (m.pull f).accepts p) :
    m.accepts (route p f) :=
  m.carry h (clasp.carries _ _)

section
variable (f : A →+ B)

/-- Reveal and take residual. -/
def slice : Packet P.flow A :=
  ⟨(p.desk.2.reveal (f ∘ p.signal)).k.bundle, p.signal, p.inj⟩

lemma slice_vanish :
    (slice p f).desk.2.Vanish (f ∘ (slice p f).signal) :=
  (p.desk.2.reveal _).kernel.vanish

lemma slice_under : (slice p f).deck.Under p.deck :=
  (Deck.under_mk ..).mpr
    ((p.desk.2.reveal (f ∘ p.signal)).kernel.dom.comp p.signal)

lemma slice_mark (m : Mark P A) (h : m.accepts p) : m.accepts (slice p f) :=
  m.carry h ((p.desk.2.reveal _).kernel.carry.comp _)

lemma slice_kernel : Deck.Kernel p.deck f (slice p f).deck where
  le := (slice_under ..).le
  zero := by
    apply (Deck.ent_mk ..).trans
    exact (p.desk.2.reveal _).kernel.trivial
  size := by
    rw [p.ent_deck, (slice p f).ent_deck, Flow.Packet.deck, Deck.map_mk, Deck.ent_mk]
    let r := p.desk.2.reveal (f ∘ p.signal)
    change p.desk.2.e ≤ r.k.e + p.desk.2.H (f ∘ p.signal)
    rw [r.kernel.e, sub_add_cancel]

end

section
variable {I : Type} [Fintype I] (r : I → Packet P.flow A)
abbrev foldContext := Ctx.pi fun i => (r i).desk.2.ctx

/-- Independent merge of a family. -/
def foldPackets : Packet P.flow (I → A) where
  desk := (Grading.merge (foldContext r)).choose.bundle
  signal a i := (r i).signal (a i)
  inj _ _ h := funext fun i => (r i).inj (congrFun h i)

lemma sprig_foldPackets :
    Sprig (foldPackets r).deck (Deck.pi (fun i => (r i).deck)) := by
  simp only [Flow.Packet.deck, Deck.pi_mk]
  exact sprig_merge (Grading.merge (foldContext r)).choose_spec _ _

lemma foldPackets_mark (i : I) (m : Mark P A) (h : m.accepts (r i)) :
    (m.pull (Pi.evalAddMonoidHom (fun _ : I => A) i)).accepts (foldPackets r) :=
  m.carry h (((Grading.merge (foldContext r)).choose_spec.carry ⟨i,()⟩).comp (r i).signal)

end

end OAI.NumberTheory.RankCircuits.Frost
