module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Sleeve
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack.Ledger.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Slab

/-!
Sample sleeve through splitting charges.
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
    [BookLaw] [Price.InitialAPI] [SplitLaw]

lemma Ledger.sleeve (h : s.Ledger x)
    {F : A.C ⟶ (mix W s.A).C} {E : A.C ⟶ (mix U B).C}
    (z : Slab U B s.mall F E s.split g)
    {r : I → ℝ} {d} (hr : Tendsto r U.f (𝓝 d))
    (hq : ∀ᶠ i in U.f, (B i).P.Quotes (s.mall i).P (g i).h.obj L.base L.base (r i)) :
    Sleeve U B E (bill W s.A F x)
      (fun i => bill (V i) (s.shop i) (g i) (s.shopFee x i)) := by
  have crew : Crew U B :=
    let ⟨d, ci, f, b⟩ := z.cheap.src
    ⟨ci, f, d, b.mono fun _ p => p.bench⟩
  have bills := h.bills crew hr hq
  exact ⟨bills, h.sample bills z.cheap.via z.eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack
