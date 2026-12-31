module

public import OAI.NumberTheory.Langlands.LatticeModificationsSceneBasic
public import OAI.NumberTheory.Langlands.PaymentCollect
import OAI.NumberTheory.Langlands.LatticeModifications.At
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Payout on generators

Relation for collecting charges from the target of an assignment of generators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits DG

theorem DG.DMap.Shows.collect_eq
    {A B : DGCat.{0}} [Stable A] [Stable B] {F : A ⟶ B} {p q} {r s : ℝ}
    (h : F.Shows p q r) (k : F.Shows p q s)
    {c : B.Obj → ℂ} (hc : IsCharge (C := B.triCat) c) :
    F.collect r c = F.collect s c := by
  funext X
  by_cases hz : IsZero X
  · rw [(hc.collect F _).isZero hz, (hc.collect F _).isZero hz]
  · rw [h.unique_scale k hz]

namespace LatticeModifications.Scene

open Lab

variable {ι : Type} {L : Lab ι} (A : Scene L) (m : Seal.Mode) (V : Venue L)

/-- There is an assignment collecting the indicated charge at this recipient.
There would be no loss asking also that these are genuine charges; we put that
hypothesis on individual lemmas instead. -/
def Payout (g : A.seed.Rep V.C.Obj) (q : V.C.Obj → ℂ)
    (p : (A.sec m).C.Obj → ℂ) : Prop :=
  ∃ r F, A.At m V.P.price g r F ∧ F.collect r q = p

/-- A chosen payout. -/
def paid (g : A.seed.Rep V.C.Obj) (q : V.C.Obj → ℂ) : (A.sec m).C.Obj → ℂ :=
  Classical.epsilon (A.Payout m V g q)

variable {A m V} {g : A.seed.Rep V.C.Obj} {p p' : (A.sec m).C.Obj → ℂ}
    {q : V.C.Obj → ℂ}

theorem At.payout {r} {F : (A.sec m).C ⟶ V.C} (h : A.At m V.P.price g r F) (q) :
    A.Payout m V g q (F.collect r q) :=
  ⟨_, _, h, rfl⟩

namespace Payout

variable (h : A.Payout m V g q p)
include h

theorem of_iso {g'} (i : g ≅ g') : A.Payout m V g' q p :=
  let ⟨_, _, a, b⟩ := h
  ⟨_, _, a.of_iso i, b⟩

theorem chosen : A.Payout m V g q (A.paid m V g q) :=
  Classical.epsilon_spec ⟨p, h⟩

theorem isCharge (hq : IsCharge (C := V.C.triCat) q) :
    IsCharge (C := (A.sec m).C.triCat) p := by
  obtain ⟨_, _, _, rfl⟩ := h
  exact hq.collect _ _

theorem post {W : Venue L} {s} {G : V.C ⟶ W.C}
    (a : ∀ ⦃z⦄, z ∈ L.tube → G.Shows (V.P.price z) (W.P.price z) s)
    {q' : W.C.Obj → ℂ} (c : IsCharge (C := W.C.triCat) q') (b : G.collect s q' = q) :
    A.Payout m W (g.post G.h) q' p := by
  obtain ⟨r, F, f, e⟩ := h
  exact ⟨_, _, f.post a, by rw [c.collect_comp, b, e]⟩

variable [SealLaw] (a : A.Ready)
  (v : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (V.P.price z))
  (hq : IsCharge (C := V.C.triCat) q)
include a v hq

theorem unique (k : A.Payout m V g q p') : p = p' := by
  obtain ⟨_, _, f, rfl⟩ := h
  obtain ⟨_, _, g, rfl⟩ := k
  obtain rfl := a.unique v f g
  exact (f.shows L.base_mem).collect_eq (g.shows L.base_mem) hq

theorem paid_eq : A.paid m V g q = p :=
  h.chosen.unique a v hq h

theorem via {r} {F : (A.sec m).C ⟶ V.C} (f : A.At m V.P.price g r F) :
    F.collect r q = p :=
  (f.payout q).unique a v hq h

end Payout
end LatticeModifications.Scene
end OAI.NumberTheory.Langlands
