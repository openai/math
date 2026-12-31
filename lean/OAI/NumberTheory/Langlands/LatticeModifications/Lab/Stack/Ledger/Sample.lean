module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent.Relay

/-!
# Sampling a bill
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack

open CategoryTheory Filter Topology Venue

variable {ι : Type} {L : Lab ι}
  {I : Type} {U : UFrame I}
  {J : I → Type} {V : ∀ i, UFrame (J i)}
  {K : Type} {W : UFrame K}
  {s : Stack U V W L} {x : ∀ k, (s.A k).C.Obj → ℂ}

variable {A : Venue L} {B : I → Venue L} {g : ∀ i, (B i).C ⟶ (s.mall i).C}
    [BookLaw] [Price.InitialAPI]

lemma Ledger.bills (h : s.Ledger x) (hb : Crew U B)
    {r : I → ℝ} {d} (hr : Tendsto r U.f (𝓝 d))
    (hq : ∀ᶠ i in U.f, (B i).P.Quotes (s.mall i).P (g i).h.obj L.base L.base (r i)) :
    Solvent U B (fun i => bill (V i) (s.shop i) (g i) (s.shopFee x i)) :=
  h.mall.pull hb hr hq

variable [SplitLaw]

lemma Ledger.sample (h : s.Ledger x)
    {F : A.C ⟶ (mix W s.A).C} {G : (mix U B).C ⟶ (mix U s.mall).C}
    {E : A.C ⟶ (mix U B).C}
    (c : Solvent U B (fun i => bill (V i) (s.shop i) (g i) (s.shopFee x i)))
    (v : (Catalog.family U B).bup.Via s.N id g G)
    (p : F ≫ s.split = E ≫ G) :
    bill W s.A F x =
      bill U B E (fun i => bill (V i) (s.shop i) (g i) (s.shopFee x i)) := by
  have e := c.via h.mall tendsto_id v (Eventually.of_forall fun _ => rfl)
  unfold bill
  rw [← h.pull, ← h.mall.charge.pull_comp, p, h.mall.charge.pull_comp, e]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack
