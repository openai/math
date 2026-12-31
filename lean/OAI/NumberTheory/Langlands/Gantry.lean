module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Cue
public import OAI.NumberTheory.Langlands.DG.Graph.Ride

/-!
# Common spectator carriage for folios

Given a machine, open hedge with a bank, setting and good
tinsel, we can specify how spectators operate directly on seed
graphs. The choices work at once for *all* folios (including
varying yaw), so can compare venue actors whenever transporting
along a yaw map.

Usage through one `obtain ⟨n⟩ := NacelleLaw.get`:
for each folio prompt and playing cue, `n.rides` gives
a ride. Use `...yaw` for a ride on a yaw-adjusted
representation. Then `...restrict` (same pullback on both) for
the final spectator level. Thus a common carriage with rides
on both. In particular can apply CurtainLaw.ticket.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Graph.Carriage

variable {A : Ac.{0}} {G : Graph}

/-- extend to seeds -/
def deck (r : G.Carriage A) (K : Graph) : (G.box K).Carriage A where
  sit x a := (r.sit x.1 a,x.2)
  edge e a := match e with
  | .horizontal f d => .horizontal (r.edge f a) d
  | .vertical x g => .vertical (r.sit x a) g
  push x _ _ f := .horizontal (r.push x.1 f) x.2

lemma Rides.yaw [Tensor A] {r : G.Carriage A} {K L : Graph}
    {C : DGCat.{0}} [Stable C] {s : ActionA C.triCat.ac A}
    {X : (G.box L).Rep C.Obj} (h : (r.deck L).Rides X.trace s) (f : K.Map L) :
    (r.deck K).Rides (X.pre ((Map.id _).box f)).trace s := by
  let F := (Map.id G).box f
  obtain ⟨i,u,w⟩ := h
  refine ⟨fun x a => i (F.obj x) a, ?_, fun x => w (F.obj x)⟩
  intro x y e a
  have k := u (F.map e) a
  cases e <;> exact k

end OAI.NumberTheory.Langlands.DG.Graph.Carriage

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

structure Nacelle [Serre.Available.{0}] where
  car {I : Type} {M : Machine I} (H : Hedge M)
    {A : Ac.{0}} [Tensor A] {s : Bench.Setting H.st.U M.bench} (c : s.Tinsel A) :
    H.Open → (∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (H.region i)) → c.Good →
    H.grove.graph.Carriage A
  rides {I D ι : Type} [AddCommGroup D] {M : Machine I} {F : Folio M D ι}
    {L : Lab ι} {r : ℕ} {m : Seal.Mode} {A : Ac.{0}} [Tensor A]
    {q : F.Prompt L m A} {e} {u : q.Cue e} :
    F.studio.Valid L r → (b : u.Plays) →
    ((car F.hedge q.c b.op.clear b.op.bank b.good).deck (relief F.eff)).Rides
      (F.gen L m).trace e

class NacelleLaw : Prop where
  get [Serre.Available.{0}] : Nonempty Nacelle

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
